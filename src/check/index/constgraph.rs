//! The `const` graph (W-Const clause 2, R-Comptime clause 2): which items each item names and
//! which `const`s it reads, built from the program and the canon table only, read by the
//! checker and by `comptime` for the order in which values are computed.

use super::*;

/// Which items each item names, as the checks of its declaration and body read them, and which
/// `const`s it names: a `const`'s *reach* is every item its initialiser names, transitively, and
/// its *dependencies* the `const`s named in its reach (W-Const clause 2). An item's names are
/// read when a reach first meets it: a reach is usually a small part of the program.
pub struct ConstGraph<'p> {
    /// Each `const` by name.
    consts: NameMap<'p, &'p ConstDecl>,
    /// Each item by its id.
    items: FxMap<ItemId, ItemRef<'p>>,
    /// The item each item and variant name names.
    named: NameMap<'p, ItemId>,
    /// Some item or variant name is declared twice.
    twice: bool,
    /// Per item, the `const`s it names.
    uses: FxMap<ItemId, BTreeSet<&'p str>>,
    /// The items naming a `const` as a length or fact term its type cannot be (W-Const clause
    /// 3): no value was written there.
    misused: ItemSet,
    /// Per item met so far, the items it names.
    edges: RefCell<FxMap<ItemId, Rc<[ItemId]>>>,
    /// Per item met so far, the items it names where no local binds the name (`run_reach`).
    run_edges: RefCell<FxMap<ItemId, Rc<[ItemId]>>>,
    /// Per trait effect, its `canon` declarations: a `canon` installation of the effect may
    /// enter any of their handlers.
    canons: CanonTable<'p>,
}

/// A function of another package or an `extern` a compile-time root runs, the item whose code
/// names it and the root whose walk entered that item (`ConstGraph::crossings`).
pub(in crate::check) struct Crossing<'p> {
    pub(in crate::check) at: ItemRef<'p>,
    pub(in crate::check) to: ItemRef<'p>,
    pub(in crate::check) root: ItemId,
    /// Reached only through a `canon` declaration, which the walk enters for every type.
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
        self.consts.get(n).copied()
    }

    /// `new`, reading the canon table an `Index` built (`Index::canons`).
    pub(in crate::check) fn sharing(prog: &'p Program, canons: CanonTable<'p>) -> Self {
        let mut named: NameMap<ItemId> = NameMap::default();
        let mut twice = false;
        for (n, s) in namespace(prog) {
            match named.entry(n) {
                std::collections::hash_map::Entry::Occupied(_) => twice = true,
                std::collections::hash_map::Entry::Vacant(e) => _ = e.insert(s.item),
            }
        }
        let items = prog.items().map(|i| (i.span().item, i)).collect();
        let consts: NameMap<&ConstDecl> =
            prog.consts.iter().map(|c| (c.name.as_str(), c)).collect();
        let mut uses: FxMap<ItemId, BTreeSet<&str>> = FxMap::default();
        let mut misused = ItemSet::default();
        for r in &prog.const_refs {
            if let Some(c) = consts.get(r.name.as_str()) {
                uses.entry(r.item).or_default().insert(c.name.as_str());
                if !fits(r.role, c) {
                    misused.insert(r.item);
                }
            }
        }
        ConstGraph {
            consts,
            items,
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

    /// The items `i` names: those its declaration and bodies name, and the `const`s it reads.
    fn edges(&self, i: ItemId) -> Rc<[ItemId]> {
        self.edges_by(&self.edges, i, |m, _| {
            m.items.into_iter().chain(m.values).collect()
        })
    }

    /// `edges`, but a variable or a closure's moved name only where no local or parameter of
    /// the body binds it (`free_values`): a local named like an item names no item.
    fn run_edges(&self, i: ItemId) -> Rc<[ItemId]> {
        self.edges_by(&self.run_edges, i, |m, item| {
            let free = free_values(item);
            let values = m.values.into_iter().filter(|n| free.contains(n));
            m.items.into_iter().chain(values).collect()
        })
    }

    /// The edges of `i`, kept in `cache`: the items `names` picks of its mentions name, the
    /// `const`s it reads, and an effect's `canon` declarations.
    fn edges_by(
        &self,
        cache: &RefCell<FxMap<ItemId, Rc<[ItemId]>>>,
        i: ItemId,
        names: impl FnOnce(Mentions<'p>, ItemRef<'p>) -> Vec<&'p str>,
    ) -> Rc<[ItemId]> {
        if let Some(e) = cache.borrow().get(&i) {
            return e.clone();
        }
        let mut ns = Vec::new();
        let mut canons: &[&CanonDecl] = &[];
        if let Some(&item) = self.items.get(&i) {
            let mut m = Mentions::default();
            item_names(item, &mut m);
            ns = names(m, item);
            if let ItemRef::Effect(e) = item {
                canons = (self.canons.get(e.name.as_str())).map_or(&[], Vec::as_slice);
            }
        }
        let mut out: Vec<ItemId> = (ns.iter().filter_map(|n| self.named.get(n).copied()))
            .chain((self.uses.get(&i).into_iter().flatten()).map(|c| self.consts[c].span.item))
            .chain(canons.iter().map(|c| c.span.item))
            .collect();
        out.sort_unstable();
        out.dedup();
        let out: Rc<[ItemId]> = out.into();
        cache.borrow_mut().insert(i, out.clone());
        out
    }

    /// The items `from` names, transitively, itself included.
    pub fn reach(&self, from: ItemId) -> ItemSet {
        self.reach_by(from, true, |_| true)
    }

    /// `reach` over `run_edges`: the items a run from `from` may enter, a name a local binds
    /// reaching nothing. What `weir test` blocks a test by (`runnable`).
    pub fn run_reach(&self, from: ItemId) -> ItemSet {
        let mut seen = ItemSet::default();
        seen.insert(from);
        let mut work = vec![from];
        while let Some(i) = work.pop() {
            for &j in self.run_edges(i).iter() {
                if seen.insert(j) {
                    work.push(j);
                }
            }
        }
        seen
    }

    /// The items `from` names, transitively, itself included, entering no trait's `canon`
    /// declarations: a `canon` installation hands its handler values only of the installer's
    /// type arguments. A value code in `from` holds is of a type among them, or of one of its
    /// type parameters (R-NoAmbient).
    pub(super) fn names(&self, from: ItemId) -> ItemSet {
        self.reach_by(from, true, |j| {
            !matches!(self.items.get(&j), Some(ItemRef::Canon(_)))
        })
    }

    /// `names` of what `from`'s declaration and bodies name, so `from` itself only when that
    /// names it back: the types a struct's drop glue may destroy, which runs for `self` and
    /// destroys only what its fields and body hold.
    pub(super) fn names_within(&self, from: ItemId) -> ItemSet {
        self.reach_by(from, false, |j| {
            !matches!(self.items.get(&j), Some(ItemRef::Canon(_)))
        })
    }

    fn reach_by(&self, from: ItemId, itself: bool, enter: impl Fn(ItemId) -> bool) -> ItemSet {
        let mut seen = ItemSet::default();
        if itself {
            seen.insert(from);
        }
        let mut work = vec![from];
        while let Some(i) = work.pop() {
            for &j in self.edges(i).iter() {
                if enter(j) && seen.insert(j) {
                    work.push(j);
                }
            }
        }
        seen
    }

    /// The item of id `i`.
    pub(in crate::check) fn item(&self, i: ItemId) -> Option<ItemRef<'p>> {
        self.items.get(&i).copied()
    }

    /// What the compile-time roots `roots`, of one package, run that `inside` places outside it
    /// (R-Comptime clause 8): each function of another package and each `extern`, with the
    /// item naming it. The walk enters what is inside, once for all the roots; of an effect
    /// elsewhere, only the `canon` declarations inside (an `impl` of another package's
    /// trait); nothing else elsewhere. The prelude, in no package, is elsewhere: it declares no
    /// function. What the code names is entered before what only a `canon` declaration leads
    /// to, so `by_canon` holds of an item no other route reaches.
    pub(in crate::check) fn crossings(
        &self,
        roots: &[ItemId],
        inside: impl Fn(ItemRef<'p>) -> bool,
    ) -> Vec<Crossing<'p>> {
        // Each item entered, with the root whose walk entered it.
        let mut entered: FxMap<ItemId, ItemId> = roots.iter().map(|&r| (r, r)).collect();
        let mut named: Vec<ItemId> = roots.to_vec();
        let mut through_canon: Vec<(ItemId, ItemId)> = Vec::new();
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
            let (Some(&at), Some(&root)) = (self.items.get(&i), entered.get(&i)) else {
                continue;
            };
            for &j in self.run_edges(i).iter() {
                let Some(&to) = self.items.get(&j) else {
                    continue;
                };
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
                    (false, ItemRef::Effect(e)) => {
                        for &c in self.canons.get(e.name.as_str()).into_iter().flatten() {
                            if inside(ItemRef::Canon(c)) {
                                through_canon.push((c.span.item, root));
                            }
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
        let comp = self.components(self.consts.values().map(|c| c.span.item));
        let named_back: NameSet = (self.uses.iter())
            .filter_map(|(i, cs)| Some((comp.get(i)?, cs)))
            .flat_map(|(ci, cs)| {
                cs.iter()
                    .filter(|&&n| comp.get(&self.consts[n].span.item) == Some(ci))
                    .copied()
            })
            .collect();
        move |c| match self.consts.get(c.name.as_str()) {
            Some(&d) if std::ptr::eq(d, c) => named_back.contains(c.name.as_str()),
            _ => self.deps(c).contains(c.name.as_str()),
        }
    }

    /// The strongly connected component of each item reachable from `roots`, numbered
    /// (Tarjan's algorithm, with an explicit stack: a chain of items is as deep as it is long).
    fn components(&self, roots: impl Iterator<Item = ItemId>) -> FxMap<ItemId, usize> {
        // Per item met: its discovery number and the lowest one it reaches on the stack.
        let mut num: FxMap<ItemId, (usize, usize)> = FxMap::default();
        let mut comp: FxMap<ItemId, usize> = FxMap::default();
        let mut stack: Vec<ItemId> = Vec::new();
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
        let unvalued = |c: &&str| self.consts[c].eval.value().is_none();
        let mut out: ItemSet = (self.uses.iter())
            .filter(|(_, cs)| cs.iter().any(unvalued))
            .map(|(&i, _)| i)
            .chain(self.misused.iter().copied())
            .collect();
        if out.is_empty() {
            return out;
        }
        let mut rev: FxMap<ItemId, Vec<ItemId>> = FxMap::default();
        for &i in self.items.keys() {
            for &j in self.edges(i).iter() {
                rev.entry(j).or_default().push(i);
            }
        }
        let mut work: Vec<ItemId> = out.iter().copied().collect();
        while let Some(j) = work.pop() {
            for &i in rev.get(&j).into_iter().flatten() {
                if out.insert(i) {
                    work.push(i);
                }
            }
        }
        out
    }
}

/// The names an item's declaration and bodies mention, apart by whether a local may bind them.
#[derive(Default)]
struct Mentions<'p> {
    /// Names only an item can be: types, callees, handlers, variants, effects, bounds.
    items: Vec<&'p str>,
    /// Names a local may bind too: a variable, a closure's moved name.
    values: Vec<&'p str>,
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

fn cap_names<'a>(cs: &'a [CapParam], ns: &mut Vec<&'a str>) {
    for c in cs {
        ns.push(c.effect.as_str());
        c.effect_args.iter().for_each(|(t, _)| ty_names(t, ns));
    }
}

/// The struct, enum and effect names in `t`.
fn ty_names<'a>(t: &'a Ty, ns: &mut Vec<&'a str>) {
    match t {
        Ty::Named(n, _, _) => ns.push(n),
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
fn bound_names<'a>(b: &'a BoundExpr, ns: &mut Vec<&'a str>) {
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
    let targs = |ts: &'a [(Ty, Span)], ns: &mut Vec<&'a str>| {
        ts.iter().for_each(|(t, _)| ty_names(t, ns));
    };
    match &e.kind {
        ExprKind::Within(b, _) => bound_names(b, ns),
        ExprKind::Call {
            callee, targs: ts, ..
        } => {
            ns.push(callee);
            targs(ts, ns);
        }
        ExprKind::With {
            handler, targs: ts, ..
        } => {
            ns.push(handler);
            targs(ts, ns);
        }
        ExprKind::WithCanon {
            effect, targs: ts, ..
        } => {
            ns.push(effect);
            targs(ts, ns);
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
        ExprKind::StructLit(n, ts, _)
        | ExprKind::New {
            name: n, targs: ts, ..
        } => {
            ns.push(n);
            targs(ts, ns);
        }
        ExprKind::Var(n) => values.push(n),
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
