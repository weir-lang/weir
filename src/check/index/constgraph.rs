//! The `const` graph (W-Const clause 2, R-Comptime clause 2): which items each item names and
//! which `const`s it reads, built from the program and the canon table only, read by the
//! checker and by `comptime` for the order in which values are computed.

use super::installs::{Args, Installs, installed};
use super::*;

/// Which items each item names, as the checks of its declaration and body read them, and which
/// `const`s it names: a `const`'s *reach* is every item its initialiser names, transitively, and
/// its *dependencies* the `const`s named in its reach (W-Const clause 2). An item's names are
/// read when a reach first meets it: a reach is usually a small part of the program.
///
/// Several items may have one id: a closure literal's struct, handler and `canon` declaration
/// have that of the item it is written in. So the graph's nodes are places in program order
/// (`Node`), and a reach is told by the ids of the items in it.
pub struct ConstGraph<'p> {
    /// Each `const` by name, with its node.
    consts: NameMap<'p, (Node, &'p ConstDecl)>,
    /// Each item by its node.
    items: Vec<ItemRef<'p>>,
    /// The nodes of each id, by id.
    ids: Vec<(ItemId, Node)>,
    /// Each `canon` declaration's node.
    canon_nodes: FxMap<*const CanonDecl, Node>,
    /// The item each item and variant name names.
    named: NameMap<'p, Node>,
    /// Some item or variant name is declared twice.
    twice: bool,
    /// Per item, the `const`s it names.
    uses: FxMap<ItemId, BTreeSet<&'p str>>,
    /// The items naming a `const` as a length or fact term its type cannot be (W-Const clause
    /// 3): no value was written there.
    misused: ItemSet,
    /// Per item met so far, the items it names and the `canon` declarations it enters.
    edges: RefCell<FxMap<Node, Rc<[Node]>>>,
    /// `edges` per item met so far where no local binds the name (`run_reach`).
    run_edges: RefCell<FxMap<Node, Rc<[Node]>>>,
    /// Per trait effect, its `canon` declarations.
    canons: CanonTable<'p>,
}

/// An item's place in `Program::items`.
type Node = usize;

/// A function of another package or an `extern` a compile-time root runs, the item whose code
/// names it and the root whose walk entered that item (`ConstGraph::crossings`).
pub(in crate::check) struct Crossing<'p> {
    pub(in crate::check) at: ItemRef<'p>,
    pub(in crate::check) to: ItemRef<'p>,
    pub(in crate::check) root: ItemId,
    /// Reached only through a `canon` declaration.
    pub(in crate::check) by_canon: bool,
}

/// Whether `c` can be read as `role` asks (W-Const clause 3): a length is a `usize`, a fact term
/// an integer.
pub(in crate::check) fn fits(role: ConstRole, c: &ConstDecl) -> bool {
    match role {
        ConstRole::Value => true,
        ConstRole::Len => c.ty == Ty::Fixed(IntTy::Usize),
        ConstRole::Fact => matches!(c.ty, Ty::Int | Ty::Fixed(_)),
    }
}

impl<'p> ConstGraph<'p> {
    pub fn new(prog: &'p Program) -> Self {
        Self::sharing(prog, canon_table(prog))
    }
    /// The `const` named `n`.
    pub(in crate::check) fn const_decl(&self, n: &str) -> Option<&'p ConstDecl> {
        self.consts.get(n).map(|&(_, c)| c)
    }

    /// `new`, reading the canon table an `Index` built (`Index::canons`).
    pub(in crate::check) fn sharing(prog: &'p Program, canons: CanonTable<'p>) -> Self {
        let items: Vec<ItemRef> = prog.items().collect();
        let mut named: NameMap<Node> = NameMap::default();
        let mut twice = false;
        let mut consts: NameMap<(Node, &ConstDecl)> = NameMap::default();
        let mut canon_nodes = FxMap::default();
        for (k, &item) in items.iter().enumerate() {
            match item {
                ItemRef::Const(c) => _ = consts.insert(&c.name, (k, c)),
                ItemRef::Canon(c) => _ = canon_nodes.insert(std::ptr::from_ref(c), k),
                _ => {}
            }
            for (n, _) in item_namespace(item) {
                match named.entry(n) {
                    std::collections::hash_map::Entry::Occupied(_) => twice = true,
                    std::collections::hash_map::Entry::Vacant(e) => _ = e.insert(k),
                }
            }
        }
        let mut ids: Vec<(ItemId, Node)> = (items.iter().enumerate())
            .map(|(k, i)| (i.span().item, k))
            .collect();
        ids.sort_unstable();
        let mut uses: FxMap<ItemId, BTreeSet<&str>> = FxMap::default();
        let mut misused = ItemSet::default();
        for r in &prog.const_refs {
            if let Some((_, c)) = consts.get(r.name.as_str()) {
                uses.entry(r.item).or_default().insert(c.name.as_str());
                if !fits(r.role, c) {
                    misused.insert(r.item);
                }
            }
        }
        ConstGraph {
            consts,
            items,
            ids,
            canon_nodes,
            named,
            twice,
            uses,
            misused,
            edges: RefCell::default(),
            run_edges: RefCell::default(),
            canons,
        }
    }

    /// Whether an item name is declared twice (W-Name): every lookup of it is ambiguous, so the
    /// checker checks no unit, and no initialiser's reach can be known to check clean.
    pub fn declares_twice(&self) -> bool {
        self.twice
    }

    /// The nodes of the items of id `i`.
    fn nodes(&self, i: ItemId) -> impl Iterator<Item = Node> + '_ {
        let from = self.ids.partition_point(|&(x, _)| x < i);
        (self.ids[from..].iter())
            .take_while(move |&&(x, _)| x == i)
            .map(|&(_, k)| k)
    }

    /// The items `i` names: those its declaration and bodies name, the `const`s it reads, and
    /// the `canon` declarations its installations resolve to (`installed`). A declaration of
    /// the same trait at another type is none of them, whatever the bodies of the program
    /// elaboration left out.
    fn edges(&self, i: Node) -> Rc<[Node]> {
        self.edges_by(&self.edges, i, |_| true)
    }

    /// `edges`, but a variable or a closure's moved name only where no local or parameter of
    /// the body binds it (`free_values`): a local named like an item names no item.
    fn run_edges(&self, i: Node) -> Rc<[Node]> {
        let free = std::cell::OnceCell::new();
        self.edges_by(&self.run_edges, i, |n| {
            free.get_or_init(|| free_values(self.items[i])).contains(n)
        })
    }

    /// The edges of `i`, kept in `cache`, of the names a local may bind those `value` takes.
    fn edges_by(
        &self,
        cache: &RefCell<FxMap<Node, Rc<[Node]>>>,
        i: Node,
        value: impl Fn(&str) -> bool,
    ) -> Rc<[Node]> {
        if let Some(e) = cache.borrow().get(&i) {
            return e.clone();
        }
        let item = self.items[i];
        let mut m = Mentions::default();
        item_names(item, &mut m);
        let decl = |n: &str| Some(self.items[*self.named.get(n)?]);
        let canons = installed(&self.canons, &decl, item, &m.items.installs);
        let values = m.values.into_iter().filter(|n| value(n));
        let uses = self.uses.get(&item.span().item).into_iter().flatten();
        let mut out: Vec<Node> = (m.items.names.into_iter().chain(values))
            .filter_map(|n| self.named.get(n).copied())
            .chain(uses.map(|c| self.consts[c].0))
            .chain((canons.into_iter()).map(|c| self.canon_nodes[&std::ptr::from_ref(c)]))
            .collect();
        out.sort_unstable();
        out.dedup();
        let out: Rc<[Node]> = out.into();
        cache.borrow_mut().insert(i, out.clone());
        out
    }

    /// The items `from` names, transitively, itself included.
    pub fn reach(&self, from: ItemId) -> ItemSet {
        let seen = self.reach_by(self.nodes(from), |i| self.edges(i), |_| true);
        self.ids_of(from, seen)
    }

    /// `reach` over `run_edges`: the items a run from `from` may enter, a name a local binds
    /// reaching nothing. What `weir test` blocks a test by (`runnable`).
    pub fn run_reach(&self, from: ItemId) -> ItemSet {
        let seen = self.reach_by(self.nodes(from), |i| self.run_edges(i), |_| true);
        self.ids_of(from, seen)
    }

    /// `from` and the ids of `nodes`.
    fn ids_of(&self, from: ItemId, nodes: FxSet<Node>) -> ItemSet {
        let ids = nodes.into_iter().map(|k| self.items[k].span().item);
        std::iter::once(from).chain(ids).collect()
    }

    /// The structs the code of the items of id `from` names, transitively, entering no `canon`
    /// declaration: a `canon` installation hands its handler values only of the installer's
    /// type arguments. A value that code holds is of a type among them, or of one of its type
    /// parameters (R-NoAmbient).
    pub(super) fn structs(&self, from: ItemId) -> Vec<&'p StructDecl> {
        self.structs_from(self.nodes(from))
    }

    /// `structs` of the drop glue of the struct of id `from`, which runs for `self` and
    /// destroys only what its fields and body hold: the struct itself only when they name it.
    pub(super) fn structs_within(&self, from: ItemId) -> Vec<&'p StructDecl> {
        let glue = |k: &Node| matches!(self.items[*k], ItemRef::Struct(s) if s.drop.is_some());
        self.structs_from(self.nodes(from).filter(glue))
    }

    fn structs_from(&self, from: impl Iterator<Item = Node>) -> Vec<&'p StructDecl> {
        let seen = self.reach_by(
            from,
            |i| self.edges(i),
            |j| !matches!(self.items[j], ItemRef::Canon(_)),
        );
        (seen.into_iter())
            .filter_map(|k| match self.items[k] {
                ItemRef::Struct(s) => Some(s),
                _ => None,
            })
            .collect()
    }

    /// The nodes `edges` leads to from `from`, transitively, through those `enter` takes.
    fn reach_by(
        &self,
        from: impl Iterator<Item = Node>,
        edges: impl Fn(Node) -> Rc<[Node]>,
        enter: impl Fn(Node) -> bool,
    ) -> FxSet<Node> {
        let mut seen = FxSet::default();
        let mut work: Vec<Node> = from.collect();
        while let Some(i) = work.pop() {
            for &j in edges(i).iter() {
                if enter(j) && seen.insert(j) {
                    work.push(j);
                }
            }
        }
        seen
    }

    /// The `const` or function of id `i`, a compile-time root.
    pub(in crate::check) fn root(&self, i: ItemId) -> Option<ItemRef<'p>> {
        (self.nodes(i).map(|k| self.items[k]))
            .find(|r| matches!(r, ItemRef::Const(_) | ItemRef::Fn(_)))
    }

    /// What the compile-time roots `roots`, of one package, run that `inside` places outside it
    /// (R-Comptime clause 8): each function of another package and each `extern`, with the
    /// item naming it. The walk enters what is inside, once for all the roots, the `canon`
    /// declarations there of another package's trait included (an `impl` of it); nothing
    /// elsewhere. The prelude, in no package, is elsewhere: it declares no
    /// function. What the code names is entered before what only a `canon` declaration leads
    /// to, so `by_canon` holds of an item no other route reaches.
    pub(in crate::check) fn crossings(
        &self,
        roots: &[ItemId],
        inside: impl Fn(ItemRef<'p>) -> bool,
    ) -> Vec<Crossing<'p>> {
        // Each item entered, with the root whose walk entered it.
        let code = |k: &Node| matches!(self.items[*k], ItemRef::Const(_) | ItemRef::Fn(_));
        let mut entered: FxMap<Node, ItemId> = (roots.iter())
            .flat_map(|&r| self.nodes(r).filter(code).map(move |k| (k, r)))
            .collect();
        let mut named: Vec<Node> = (roots.iter())
            .flat_map(|&r| self.nodes(r).filter(code))
            .collect();
        let mut through_canon: Vec<(Node, ItemId)> = Vec::new();
        let mut out: Vec<Crossing> = Vec::new();
        loop {
            let (i, by_canon) = match named.pop() {
                Some(i) => (i, false),
                None => match through_canon.pop() {
                    Some((i, _)) if entered.contains_key(&i) => continue,
                    Some((i, root)) => {
                        entered.insert(i, root);
                        (i, true)
                    }
                    None => break,
                },
            };
            let (at, root) = (self.items[i], entered[&i]);
            for &j in self.run_edges(i).iter() {
                let to = self.items[j];
                let canon = by_canon || matches!(to, ItemRef::Canon(_));
                match (inside(to), to) {
                    (_, ItemRef::Extern(_)) | (false, ItemRef::Fn(_)) => out.push(Crossing {
                        at,
                        to,
                        root,
                        by_canon: canon,
                    }),
                    (true, _) if canon => through_canon.push((j, root)),
                    (true, _) => {
                        if let std::collections::hash_map::Entry::Vacant(e) = entered.entry(j) {
                            e.insert(root);
                            named.push(j);
                        }
                    }
                    (false, _) => {}
                }
            }
        }
        out
    }

    /// The `const`s named anywhere in `c`'s reach: those whose values `c`'s initialiser, or a
    /// check it needs, reads. `c` among them is a cycle (W-Const clause 2).
    pub(super) fn deps(&self, c: &ConstDecl) -> BTreeSet<&'p str> {
        self.deps_in(&self.reach(c.span.item))
    }

    /// The `const`s the items of `reach` name: `deps` of a reach already at hand.
    pub fn deps_in(&self, reach: &ItemSet) -> BTreeSet<&'p str> {
        (reach.iter())
            .flat_map(|i| self.uses.get(i).into_iter().flatten().copied())
            .collect()
    }

    /// Whether each `const` is among its own dependencies (`deps`), as one pass over what the
    /// initialisers reach rather than a reach per `const`. An item naming `c` is an edge to
    /// `c`'s initialiser, so `c` is its own dependency exactly when an item in the strongly
    /// connected component of its initialiser names it. A `const` whose name another one
    /// declares too (W-Name) is not the one its name's edges lead to: it takes its `deps`.
    pub fn cyclic(&self) -> impl Fn(&ConstDecl) -> bool + '_ {
        let comp = self.components(self.consts.values().map(|&(k, _)| k));
        let named_back: NameSet = (self.uses.iter())
            .flat_map(|(&i, cs)| self.nodes(i).map(move |k| (k, cs)))
            .filter_map(|(k, cs)| Some((comp.get(&k)?, cs)))
            .flat_map(|(ci, cs)| {
                cs.iter()
                    .filter(|&&n| comp.get(&self.consts[n].0) == Some(ci))
                    .copied()
            })
            .collect();
        move |c| match self.consts.get(c.name.as_str()) {
            Some(&(_, d)) if std::ptr::eq(d, c) => named_back.contains(c.name.as_str()),
            _ => self.deps(c).contains(c.name.as_str()),
        }
    }

    /// The strongly connected component of each item reachable from `roots`, numbered
    /// (Tarjan's algorithm, with an explicit stack: a chain of items is as deep as it is long).
    fn components(&self, roots: impl Iterator<Item = Node>) -> FxMap<Node, usize> {
        // Per item met: its discovery number and the lowest one it reaches on the stack.
        let mut num: FxMap<Node, (usize, usize)> = FxMap::default();
        let mut comp: FxMap<Node, usize> = FxMap::default();
        let mut stack: Vec<Node> = Vec::new();
        let mut comps = 0;
        for root in roots {
            if num.contains_key(&root) {
                continue;
            }
            let n = num.len();
            num.insert(root, (n, n));
            stack.push(root);
            // Per open item: the items it names and how many of them it has visited.
            let mut open = vec![(root, self.edges(root), 0)];
            while let Some((i, es, k)) = open.last_mut() {
                let i = *i;
                if let Some(&j) = es.get(*k) {
                    *k += 1;
                    if let Some(&(nj, _)) = num.get(&j) {
                        if !comp.contains_key(&j) {
                            let low = &mut num.get_mut(&i).expect("open").1;
                            *low = (*low).min(nj);
                        }
                    } else {
                        let n = num.len();
                        num.insert(j, (n, n));
                        stack.push(j);
                        open.push((j, self.edges(j), 0));
                    }
                    continue;
                }
                open.pop();
                let (ni, low) = num[&i];
                if let Some(&(parent, ..)) = open.last() {
                    let pl = &mut num.get_mut(&parent).expect("open").1;
                    *pl = (*pl).min(low);
                }
                if low == ni {
                    while let Some(j) = stack.pop() {
                        comp.insert(j, comps);
                        if j == i {
                            break;
                        }
                    }
                    comps += 1;
                }
            }
        }
        comp
    }

    /// The items whose reach names a `const` without a value, or reads one as a length or fact
    /// term its type cannot be: their checks may read the missing value, so they report nothing
    /// (R-Comptime clause 2).
    pub fn silenced(&self) -> ItemSet {
        let unvalued = |c: &&str| self.consts[c].1.eval.value().is_none();
        let mut out: ItemSet = (self.uses.iter())
            .filter(|(_, cs)| cs.iter().any(unvalued))
            .map(|(&i, _)| i)
            .chain(self.misused.iter().copied())
            .collect();
        if out.is_empty() {
            return out;
        }
        let mut rev: Vec<Vec<Node>> = vec![Vec::new(); self.items.len()];
        for i in 0..self.items.len() {
            for &j in self.edges(i).iter() {
                rev[j].push(i);
            }
        }
        let mut work: Vec<Node> = out.iter().flat_map(|&i| self.nodes(i)).collect();
        let mut seen: FxSet<Node> = work.iter().copied().collect();
        while let Some(j) = work.pop() {
            out.insert(self.items[j].span().item);
            work.extend(rev[j].iter().copied().filter(|&i| seen.insert(i)));
        }
        out
    }
}

/// The names an item's declaration and bodies mention, apart by whether a local may bind them.
#[derive(Default)]
struct Mentions<'p> {
    /// Names only an item can be: types, callees, handlers, variants, effects, bounds.
    items: Names<'p>,
    /// Names a local may bind too: a variable, a closure's moved name.
    values: Vec<&'p str>,
}

/// Item names met, and what the code naming them asks of the `canon` table.
#[derive(Default)]
struct Names<'p> {
    names: Vec<&'p str>,
    installs: Installs<'p>,
}

impl<'p> Names<'p> {
    fn push(&mut self, n: &'p str) {
        self.names.push(n);
    }
    fn extend(&mut self, ns: impl IntoIterator<Item = &'p str>) {
        self.names.extend(ns);
    }
    /// Declaration `n` at the type arguments `args`.
    fn instance(&mut self, n: &'p str, args: Args<'p>) {
        self.names.push(n);
        self.installs.insts.push((n, args));
        match args {
            Args::Ty(_) => {}
            Args::Code(ts) => ts.iter().for_each(|(t, _)| ty_names(t, self)),
        }
    }
}

/// The names `item`'s declaration and bodies mention: types, callees, handlers, literals,
/// variants and capability effects.
fn item_names<'p>(item: ItemRef<'p>, m: &mut Mentions<'p>) {
    match item {
        ItemRef::Effect(e) => {
            for o in &e.ops {
                o.params.iter().for_each(|p| ty_names(&p.ty, &mut m.items));
                ty_names(&o.ret, &mut m.items);
            }
        }
        ItemRef::Limit(b) => bound_names(&b.expr, &mut m.items),
        ItemRef::Struct(s) => {
            s.fields.iter().for_each(|f| ty_names(&f.ty, &mut m.items));
            m.items.extend(s.on_abort.as_deref());
            if let Some(d) = &s.drop {
                cap_names(&d.caps, &mut m.items);
                block_names(&d.body, m);
            }
        }
        ItemRef::Enum(e) => {
            for v in &e.variants {
                v.fields.iter().for_each(|(t, _)| ty_names(t, &mut m.items));
            }
        }
        ItemRef::Fn(f) => {
            cap_names(&f.caps, &mut m.items);
            f.params.iter().for_each(|p| ty_names(&p.ty, &mut m.items));
            ty_names(&f.ret, &mut m.items);
            f.limit.iter().for_each(|b| bound_names(b, &mut m.items));
            block_names(&f.body, m);
        }
        ItemRef::Extern(x) => {
            x.params.iter().for_each(|p| ty_names(&p.ty, &mut m.items));
            ty_names(&x.ret, &mut m.items);
            x.body.iter().for_each(|b| block_names(b, m));
        }
        ItemRef::Handler(h) => {
            m.items.push(&h.effect);
            cap_names(&h.caps, &mut m.items);
            h.fields.iter().for_each(|p| ty_names(&p.ty, &mut m.items));
            h.effect_args
                .iter()
                .for_each(|(t, _)| ty_names(t, &mut m.items));
            for c in &h.clauses {
                c.params.iter().for_each(|p| ty_names(&p.ty, &mut m.items));
                block_names(&c.body, m);
            }
            if let Some(b) = &h.finally {
                block_names(b, m);
            }
        }
        ItemRef::Const(c) => {
            ty_names(&c.ty, &mut m.items);
            cap_names(&c.caps, &mut m.items);
            block_names(&c.body, m);
        }
        ItemRef::Canon(c) => {
            m.items.push(&c.effect);
            m.items.push(&c.handler);
            (m.items).extend(c.overrides.iter().map(|o| o.by.as_str()));
            (c.effect_args.iter().chain(&c.targs)).for_each(|(t, _)| ty_names(t, &mut m.items));
        }
    }
}

/// The value names each body of `item` takes from outside it (`walk::free_names`), its
/// parameters and capabilities bound over it: the only ones that may name an item there.
fn free_values<'p>(item: ItemRef<'p>) -> HashSet<&'p str> {
    let caps = |cs: &'p [CapParam]| cs.iter().map(|c| c.name.as_str());
    let params = |ps: &'p [Param]| ps.iter().map(|p| p.name.as_str());
    match item {
        ItemRef::Fn(f) => walk::free_names(params(&f.params).chain(caps(&f.caps)), &f.body),
        ItemRef::Extern(x) => (x.body.iter())
            .flat_map(|b| walk::free_names(params(&x.params), b))
            .collect(),
        ItemRef::Handler(h) => {
            let clauses = (h.clauses.iter()).flat_map(|c| {
                let binders = params(&c.params).chain(c.cont.as_deref());
                walk::free_names(binders, &c.body)
            });
            let finally = (h.finally.iter()).flat_map(|b| walk::free_names([], b));
            clauses.chain(finally).collect()
        }
        ItemRef::Struct(s) => (s.drop.iter())
            .flat_map(|d| walk::free_names(caps(&d.caps), &d.body))
            .collect(),
        ItemRef::Const(c) => walk::free_names(caps(&c.caps), &c.body),
        ItemRef::Effect(_) | ItemRef::Limit(_) | ItemRef::Enum(_) | ItemRef::Canon(_) => {
            HashSet::new()
        }
    }
}

fn cap_names<'a>(cs: &'a [CapParam], ns: &mut Names<'a>) {
    for c in cs {
        ns.push(c.effect.as_str());
        c.effect_args.iter().for_each(|(t, _)| ty_names(t, ns));
    }
}

/// The struct, enum and effect names in `t`.
fn ty_names<'a>(t: &'a Ty, ns: &mut Names<'a>) {
    match t {
        Ty::Named(n, _, args) => ns.instance(n, Args::Ty(args)),
        Ty::Owner(_, _, ts) => ts.iter().for_each(|t| ty_names(t, ns)),
        Ty::Fn(f) | Ty::Dyn(_, _, _, f) => {
            cap_names(&f.caps, ns);
            f.limit.iter().for_each(|b| bound_names(b, ns));
        }
        scalar_ty!()
        | Ty::Mem(_)
        | Ty::Param(_)
        | Ty::Borrow(..)
        | Ty::Boxed(..)
        | Ty::RRef(..)
        | Ty::Ptr(..)
        | Ty::Slice(..)
        | Ty::Gen(..)
        | Ty::Rc(..)
        | Ty::Cont(..)
        | Ty::Queue(..)
        | Ty::Atomic(_)
        | Ty::Mutex(_)
        | Ty::Slots(..)
        | Ty::Array(..) => {}
    }
    for (_, a) in t.args() {
        ty_names(a, ns);
    }
}

/// The bounds and effects bound expression `b` names.
fn bound_names<'a>(b: &'a BoundExpr, ns: &mut Names<'a>) {
    ns.extend(b.bound_names().chain(b.effect_names()));
}

/// The item names `b` mentions, at any depth.
fn block_names<'a>(b: &'a Block, m: &mut Mentions<'a>) {
    walk_nodes(b, &mut |n| match n {
        walk::Node::Let(_, _, Some((t, _)), _) => ty_names(t, &mut m.items),
        walk::Node::Let(..) => {}
        walk::Node::Expr(e) => expr_names(e, m),
    });
}

fn expr_names<'a>(e: &'a Expr, m: &mut Mentions<'a>) {
    let Mentions { items: ns, values } = m;
    match &e.kind {
        ExprKind::Within(b, _) => bound_names(b, ns),
        ExprKind::Call {
            callee: n, targs, ..
        }
        | ExprKind::With {
            handler: n, targs, ..
        } => ns.instance(n, Args::Code(targs)),
        ExprKind::WithCanon { effect, targs, .. } => {
            ns.push(effect);
            (ns.installs.canons).push((effect, targs.first().map(|(t, _)| t)));
            targs.iter().for_each(|(t, _)| ty_names(t, ns));
        }
        ExprKind::FieldLoop {
            domain: LoopDomain::Variants(t, _) | LoopDomain::Fields(t, _),
            ..
        }
        | ExprKind::ReflectLit {
            domain: LoopDomain::Variants(t, _) | LoopDomain::Fields(t, _),
            ..
        } => ty_names(t, ns),
        ExprKind::Reflect(ReflectQuery::TypeName(t, _)) => ty_names(t, ns),
        // `new[c] (e)` names nothing itself.
        ExprKind::New {
            init: NewInit::Value(_),
            ..
        } => {}
        ExprKind::StructLit(n, targs, _) | ExprKind::New { name: n, targs, .. } => {
            ns.instance(n, Args::Code(targs));
        }
        ExprKind::Var(n) => {
            values.push(n);
            ns.installs.insts.push((n, Args::Ty(&[])));
        }
        ExprKind::Match { arms, .. } => ns.extend(
            arms.iter()
                .flat_map(|a| &a.pats)
                .map(|v| v.variant.as_str()),
        ),
        ExprKind::OnAbort(_, Guard::Canonical(n, _)) => ns.push(n),
        ExprKind::Closure {
            caps,
            params,
            ret,
            moves,
            ..
        } => {
            cap_names(caps, ns);
            params.iter().for_each(|p| ty_names(&p.ty, ns));
            ty_names(ret, ns);
            for mv in moves {
                values.push(&mv.name);
                if let Some(Guard::Canonical(n, _)) = &mv.guard {
                    ns.push(n);
                }
            }
        }
        ExprKind::Hole(_, Some((t, _))) => ty_names(t, ns),
        // A `const` is an edge through `ConstGraph::uses`; the rest name no item.
        ExprKind::Const(..)
        | ExprKind::Hole(_, None)
        | ExprKind::OnAbort(_, Guard::Block(_))
        | ExprKind::Unit
        | ExprKind::Int(_)
        | ExprKind::IntLit(..)
        | ExprKind::FloatLit(..)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Str(_)
        | ExprKind::ByteStr(_)
        | ExprKind::Field(..)
        | ExprKind::Borrow(..)
        | ExprKind::Deref(..)
        | ExprKind::Assign(..)
        | ExprKind::Perform { .. }
        | ExprKind::If(..)
        | ExprKind::Dyn { .. }
        | ExprKind::Activate { .. }
        | ExprKind::Discard(_)
        | ExprKind::Forget(_)
        | ExprKind::Destroy { .. }
        | ExprKind::Event(_)
        | ExprKind::Loop(..)
        | ExprKind::For { .. }
        | ExprKind::Block(_)
        | ExprKind::Shield(_)
        | ExprKind::Unsafe(_)
        | ExprKind::Binary(..)
        | ExprKind::Resume(..)
        | ExprKind::Cancel(_)
        | ExprKind::Abort(_)
        | ExprKind::Par { .. }
        | ExprKind::Return(_)
        | ExprKind::Break(..)
        | ExprKind::Continue(_)
        | ExprKind::FieldLoop {
            domain: LoopDomain::VariantFields(..),
            ..
        }
        | ExprKind::ReflectField(..)
        | ExprKind::Reflect(ReflectQuery::Name(_) | ReflectQuery::Index(_))
        | ExprKind::VariantMatch { .. }
        | ExprKind::ReflectLit {
            domain: LoopDomain::VariantFields(..),
            ..
        }
        | ExprKind::ReflectMatch { .. }
        | ExprKind::ArrayLit(_)
        | ExprKind::Uninit => {}
    }
}
