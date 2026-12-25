//! Operands in written order (surface.md §5 "Order"). An operand is what it yields when its turn
//! comes, and stays in place only when nothing evaluated between that turn and the place can
//! change what it yields, or writes by name what it lends. Lowering binds a borrowed temporary
//! before its statement, so what is written before the temporary is evaluated after it; here,
//! before the implicit drops of a body are placed, each operand the temporary could change is
//! bound first, and with it each written earlier that it could change in turn.
//!
//! One walk visits a statement in written order, each temporary's value where the temporary
//! stands, and logs what each operand reads and writes (`Does`, over `Spot`s). A temporary looks
//! up in the log only the spots it touches, so a statement costs what it holds.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet, VecDeque};

use super::{IdGen, Index, take_expr, temp_annotation};
use crate::fxhash::{FxMap, FxSet};
use crate::surface::ExprTypes;
use crate::syntax::{
    Block, Builtin, CapArg, CapArgKind, CapParam, Child, ChildMut, Expr, ExprId, ExprKind, HOME,
    MatchMode, Mutability, Span, Stmt, Ty, TyName, TypeParam,
};

/// Puts the operands of `body`, whose capability parameters are `caps`, in written order. The
/// locals it assigns whole.
pub(super) fn order_body(
    idx: &Index<'_>,
    tparams: &[TypeParam],
    caps: &[CapParam],
    types: &mut ExprTypes,
    ids: &mut IdGen,
    body: &mut Block,
) -> HashSet<String> {
    let mut order = Order {
        idx,
        tparams,
        types,
        ids,
        next: 0,
        effects: HashMap::new(),
        locals: HashMap::new(),
        assigned: HashSet::new(),
        held: Vec::new(),
        paths: RefCell::new(Paths {
            up: vec![WHOLE],
            longer: FxMap::default(),
        }),
        carries: RefCell::default(),
    };
    order.local("self");
    order.declare_caps(caps);
    order.name(Child::Block(body));
    order.hold(Child::Block(body));
    order.node(ChildMut::Block(body));
    order.assigned
}

/// What an operand reads or writes. One spot overlaps another it is, is part of, or holds.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Spot {
    /// The storage of a local, by its number, at a path of its fields (`Paths`).
    Local(u32, u32),
    /// What a local reaches: through a pointer in it, or by running it, a closure or a
    /// capability; at a path from there, where the local is the pointer.
    Behind(u32, u32),
    /// Storage more than one name may write: behind an `Rc`, a `Ref` or a `Gen`, in an `Atomic`
    /// or a `Mutex`.
    Shared,
    /// The state of a handler around the body, which its other clauses write.
    State,
    /// What the program shows outside: its trace.
    World,
    /// The values whose drop runs something, which code that ends the statement drops, the last
    /// made first.
    Made,
}

/// What evaluating something does.
#[derive(Default)]
struct Does {
    reads: Vec<Spot>,
    writes: Vec<Spot>,
    /// It may end the statement, after which what was written shows.
    stops: bool,
    /// It calls something.
    runs: bool,
    /// It may leave the code around it, on a test that what is written after it may rest on.
    leaves: bool,
}

impl Does {
    fn both(&mut self, spots: [Spot; 2]) {
        self.reads.extend(spots);
        self.writes.extend(spots);
    }

    /// Code the body cannot see runs.
    fn outside(&mut self) {
        self.both([Spot::Shared, Spot::World]);
        self.both([Spot::State; 2]);
    }
}

/// A handler's `self`.
const SELF: u32 = 0;

/// The path of a place that is no field of another.
const WHOLE: u32 = 0;

/// Paths of field names, by number.
struct Paths {
    /// The path each is one field longer than; `WHOLE`'s own.
    up: Vec<u32>,
    longer: FxMap<(u32, String), u32>,
}

impl Paths {
    fn field(&mut self, path: u32, name: &str) -> u32 {
        *(self.longer.entry((path, name.to_string()))).or_insert_with(|| {
            self.up.push(path);
            u32::try_from(self.up.len() - 1).expect("fewer paths")
        })
    }
}

/// Where a place is.
struct Way<'e> {
    /// The local it starts from, or an expression that is no place.
    base: &'e Expr,
    /// The path of each pointer loaded on the way, and whether it is behind another.
    loaded: Vec<(bool, u32)>,
    /// The place itself: behind a pointer, and its path from there.
    behind: bool,
    path: u32,
    /// Whether one of the pointers is a handle.
    shares: bool,
}

/// What a value of a type can carry.
#[derive(Clone, Copy, Default)]
struct Carries {
    /// A borrow, or code that may hold one.
    points: bool,
    /// Code, which writes what it holds whatever borrow it is called through.
    code: bool,
    /// A handle to storage others share.
    shares: bool,
}

struct Order<'a, 'p> {
    idx: &'a Index<'p>,
    tparams: &'a [TypeParam],
    types: &'a mut ExprTypes,
    ids: &'a mut IdGen,
    /// The last `__oN` bound.
    next: u32,
    /// The effect of each capability the body names; none for a name bound to two.
    effects: HashMap<String, Option<String>>,
    /// The number of each local, capability and region the body names.
    locals: HashMap<String, u32>,
    /// The locals the body assigns whole.
    assigned: HashSet<String>,
    /// Per local, what its `Spot::Behind` may be besides itself, and whether it can write it.
    held: Vec<Vec<(Spot, bool)>>,
    paths: RefCell<Paths>,
    carries: RefCell<FxMap<Ty, Carries>>,
}

/// Whether `name` is `prefix` and a number.
fn numbered(name: &str, prefix: &str) -> bool {
    (name.strip_prefix(prefix))
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

/// Whether `name` is a temporary lowering bound before the statement that uses it, `__b1`.
fn is_temp(name: &str) -> bool {
    numbered(name, "__b")
}

/// Whether `name` is one lowering gave an operand it bound in a block of its own, `__u1`
/// (`lower/expr/construct.rs`).
fn is_operand(name: &str) -> bool {
    numbered(name, "__u")
}

/// Whether `name` holds an operand bound ahead of the one place that uses it, `__o1` or `__u1`.
pub(super) fn is_bound(name: &str) -> bool {
    numbered(name, "__o") || is_operand(name)
}

/// The temporary `s` binds, and its value.
fn temp_let(s: &Stmt) -> Option<(&str, &Expr)> {
    match s {
        Stmt::Let { name, init, .. } if is_temp(name) => Some((name, init)),
        _ => None,
    }
}

/// Moves the temporary of each `{ let __b1 = &e; 3usize }` under `e` to `run`, the length left in
/// its place: `run`'s names by the lengths they stand for. What runs apart from the statement, a
/// block's or an arm's, keeps its own.
fn lift_lengths(e: &mut Expr, run: &mut Vec<Stmt>, lengths: &mut HashMap<ExprId, String>) {
    if let ExprKind::Block(b) = &mut e.kind {
        if let [s] = &b.stmts[..]
            && let Some((name, _)) = temp_let(s)
            && let Some(n) = &b.tail
            && matches!(n.kind, ExprKind::IntLit(..) | ExprKind::Const(..))
        {
            lengths.insert(n.id, name.to_string());
            run.append(&mut b.stmts);
            *e = *b.tail.take().expect("the length");
        }
        return;
    }
    if let ExprKind::Match { scrutinee, .. } = &mut e.kind {
        return lift_lengths(scrutinee, run, lengths);
    }
    ChildMut::Expr(e).children(|c| {
        if let ChildMut::Expr(x) = c {
            lift_lengths(x, run, lengths);
        }
    });
}

/// The operands of `place op= e`, `place = place op e` whose two places are one expression: the
/// place read again and `e`, which is written before it.
fn compound<'e>(place: &Expr, value: &'e Expr) -> Option<(&'e Expr, &'e Expr)> {
    let (again, e) = match &value.kind {
        ExprKind::Binary(_, a, b) => (&**a, &**b),
        // Of `Bool`s an `if` on the first, the second in the branch that is no literal.
        ExprKind::If(a, t, f) => {
            let (t, f) = (t.tail.as_deref()?, f.tail.as_deref()?);
            (&**a, if f.is_literal() { t } else { f })
        }
        ExprKind::Call { args, .. } => match &args[..] {
            [a, b] => (a, b),
            _ => return None,
        },
        _ => return None,
    };
    (place.is_place() && again.is_place() && again.span == place.span).then_some((again, e))
}

/// The local place `p` is rooted at.
fn root(p: &Expr) -> Option<&str> {
    match &p.kind {
        ExprKind::Var(x) => Some(x),
        ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) | ExprKind::Deref(b, _) => root(b),
        _ => None,
    }
}

/// What is evaluated for an expression, in order.
enum Part<'e> {
    /// A local a place is rooted at, perhaps a temporary.
    Root(&'e str),
    Child(Child<'e>),
}

/// How a place is used.
#[derive(Clone, Copy, PartialEq)]
enum Use {
    Read,
    /// Its address is taken: only what leads to it is read.
    Address,
    Write,
}

type Temps<'t, 'e> = HashMap<&'e str, (usize, &'e Expr)>;

/// What `Walk` found must be done, in order.
enum Step {
    /// The operand is bound.
    Bind(ExprId),
    /// The temporary is.
    Temp(usize),
}

/// An operand visited, or one being visited.
struct Node {
    id: ExprId,
    /// The visited operand it is part of; itself for the largest.
    whole: usize,
    /// Its entries in the log, with those of what it is made of and their temporaries.
    log: (usize, usize),
    /// It is evaluated already, bound or with a temporary it is part of.
    done: bool,
    /// Something may take it as a value from a local.
    binds: bool,
}

/// What an operand did.
struct Entry {
    node: usize,
    /// With what each spot reaches.
    reads: FxSet<Spot>,
    writes: FxSet<Spot>,
    stops: bool,
    runs: bool,
    leaves: bool,
}

/// Entries by the spots they touch, in the log's order.
#[derive(Default)]
struct Touched {
    at: FxMap<Spot, VecDeque<usize>>,
    /// By each spot that holds one they touch, itself included.
    under: FxMap<Spot, VecDeque<usize>>,
}

/// Moves the entries of `from` that come before entry `before` to `out`.
fn take_before(from: &mut VecDeque<usize>, before: usize, out: &mut Vec<usize>) {
    while let Some(at) = from.pop_front_if(|at| *at < before) {
        out.push(at);
    }
}

impl Touched {
    fn add(&mut self, s: Spot, up: impl Iterator<Item = Spot>, entry: usize) {
        self.at.entry(s).or_default().push_back(entry);
        for s in std::iter::once(s).chain(up) {
            self.under.entry(s).or_default().push_back(entry);
        }
    }

    /// Takes the entries before `before` that touch what overlaps `s`, which `up` hold.
    fn take(
        &mut self,
        s: Spot,
        up: impl Iterator<Item = Spot>,
        before: usize,
        out: &mut Vec<usize>,
    ) {
        if let Some(from) = self.under.get_mut(&s) {
            take_before(from, before, out);
        }
        for s in up {
            if let Some(from) = self.at.get_mut(&s) {
                take_before(from, before, out);
            }
        }
    }
}

/// A walk over one statement in written order.
struct Walk<'w, 'e> {
    temps: &'w Temps<'w, 'e>,
    /// The temporary each length stands for (`lift_lengths`).
    lengths: &'w HashMap<ExprId, String>,
    met: Vec<bool>,
    left: usize,
    nodes: Vec<Node>,
    log: Vec<Entry>,
    readers: Touched,
    writers: Touched,
    /// The entries that may stop, those that write, those that call and those that may leave.
    stoppers: VecDeque<usize>,
    changers: VecDeque<usize>,
    runners: VecDeque<usize>,
    leavers: VecDeque<usize>,
    steps: Vec<Step>,
}

impl Walk<'_, '_> {
    /// The largest visited operand `n` is part of, that no step evaluated ahead.
    fn whole(&mut self, n: usize) -> usize {
        let mut top = n;
        while self.nodes[top].whole != top {
            top = self.nodes[top].whole;
        }
        let mut at = n;
        while at != top {
            at = std::mem::replace(&mut self.nodes[at].whole, top);
        }
        top
    }
}

impl Order<'_, '_> {
    /// The number of local `name`.
    fn local(&mut self, name: &str) -> u32 {
        if let Some(&n) = self.locals.get(name) {
            return n;
        }
        let n = u32::try_from(self.held.len()).expect("fewer locals");
        self.locals.insert(name.to_string(), n);
        self.held.push(Vec::new());
        n
    }

    fn declare_caps(&mut self, caps: &[CapParam]) {
        for c in caps {
            self.declare_cap(&c.name, &c.effect);
        }
    }

    fn declare_cap(&mut self, name: &str, effect: &str) {
        let known = (self.effects.entry(name.to_string())).or_insert(Some(effect.to_string()));
        if known.as_deref() != Some(effect) {
            *known = None;
        }
    }

    /// Numbers the locals `n` names, and declares its capabilities.
    fn name(&mut self, n: Child<'_>) {
        match n {
            Child::Block(b) => {
                for s in &b.stmts {
                    if let Stmt::Let { name, .. } = s {
                        self.local(name);
                    }
                }
            }
            Child::Expr(e) => match &e.kind {
                ExprKind::Var(x) => {
                    self.local(x);
                }
                ExprKind::Assign(place, _) => {
                    if let ExprKind::Var(x) = &place.kind {
                        self.assigned.insert(x.clone());
                    }
                }
                ExprKind::Match { arms, .. } => {
                    for p in arms.iter().flat_map(|a| &a.pats) {
                        for (b, _) in &p.binders {
                            self.local(b);
                        }
                    }
                }
                ExprKind::VariantMatch { binder, .. } | ExprKind::ReflectMatch { binder, .. } => {
                    if let Some((b, _)) = binder {
                        self.local(b);
                    }
                }
                ExprKind::With { cap, handler, .. } => {
                    self.local(cap);
                    if let Some(h) = self.idx.handler(handler) {
                        self.declare_cap(cap, &h.effect);
                    }
                }
                ExprKind::WithCanon { cap, effect, .. } => {
                    self.local(cap);
                    self.declare_cap(cap, effect);
                }
                ExprKind::Closure { caps, .. } => self.declare_caps(caps),
                _ => {}
            },
        }
        n.children(|c| self.name(c));
    }

    fn known(&self, name: &str) -> Option<u32> {
        self.locals.get(name).copied()
    }

    /// Records in `held` what each local under `n` may point to, wherever it is given it.
    fn hold(&mut self, n: Child<'_>) {
        match n {
            Child::Block(b) => {
                for s in &b.stmts {
                    if let Stmt::Let { name, init, .. } = s {
                        self.gives(name, [Child::Expr(init)]);
                    }
                }
            }
            Child::Expr(e) => match &e.kind {
                ExprKind::Assign(p, v) => {
                    if let Some(x) = root(p) {
                        self.gives(x, [Child::Expr(v)]);
                    }
                }
                ExprKind::Match {
                    mode,
                    scrutinee,
                    arms,
                } => {
                    for p in arms.iter().flat_map(|a| &a.pats) {
                        for (b, _) in &p.binders {
                            match mode {
                                MatchMode::Value => self.gives(b, [Child::Expr(scrutinee)]),
                                MatchMode::Borrow(m) => self.views(b, *m, scrutinee),
                            }
                        }
                    }
                }
                ExprKind::VariantMatch {
                    mutability,
                    scrutinee,
                    binder: Some((b, _)),
                    ..
                }
                | ExprKind::ReflectMatch {
                    mutability,
                    scrutinee,
                    binder: Some((b, _)),
                    ..
                } => self.views(b, *mutability, scrutinee),
                ExprKind::With {
                    cap, caps, args, ..
                } => {
                    self.gives(cap, args.iter().map(Child::Expr));
                    self.gives_caps(cap, caps);
                }
                ExprKind::WithCanon { cap, caps, .. } => self.gives_caps(cap, caps),
                ExprKind::Perform { cap, args, .. } => {
                    self.gives(cap, args.iter().map(Child::Expr));
                    self.stores(args);
                }
                ExprKind::Call { args, .. } => self.stores(args),
                _ => {}
            },
        }
        n.children(|c| self.hold(c));
    }

    /// Local `name` may point to what the values of `from` do.
    fn gives<'e>(&mut self, name: &str, from: impl IntoIterator<Item = Child<'e>>) {
        let mut to = Vec::new();
        for c in from {
            self.pointers(c, &mut to);
        }
        if let Some(x) = self.known(name) {
            self.held[x as usize].extend(to);
        }
    }

    fn gives_caps(&mut self, name: &str, caps: &[CapArg]) {
        let to: Vec<_> = (caps.iter().filter_map(|c| self.behind_cap(c)))
            .map(|s| (s, true))
            .collect();
        if let Some(x) = self.known(name) {
            self.held[x as usize].extend(to);
        }
    }

    /// Local `name` views place `p`.
    fn views(&mut self, name: &str, m: Mutability, p: &Expr) {
        let mut to = Vec::new();
        self.lent(m, p, &mut to);
        if let Some(x) = self.known(name) {
            self.held[x as usize].extend(to);
        }
    }

    /// A call may store each of `args` in what another is an `&mut` of.
    fn stores(&mut self, args: &[Expr]) {
        for (i, a) in args.iter().enumerate() {
            let Ty::Borrow(Mutability::Mut, into, _) = &self.types[a.id] else {
                continue;
            };
            if !self.carries(into).points {
                continue;
            }
            let (mut into, mut from) = (Vec::new(), Vec::new());
            self.pointers(Child::Expr(a), &mut into);
            for (j, b) in args.iter().enumerate() {
                if i != j {
                    self.pointers(Child::Expr(b), &mut from);
                }
            }
            for (s, written) in into {
                if let (Spot::Behind(x, _), true) = (s, written) {
                    self.held[x as usize].extend(from.iter().copied());
                }
            }
        }
    }

    fn behind_cap(&self, cap: &CapArg) -> Option<Spot> {
        let (CapArgKind::Name(name) | CapArgKind::Region(name, _)) = &cap.kind;
        self.known(name).map(|x| Spot::Behind(x, WHOLE))
    }

    /// Adds to `out` what the value of `n` may point to, and whether it can write it.
    fn pointers(&self, n: Child<'_>, out: &mut Vec<(Spot, bool)>) {
        let Child::Expr(e) = n else {
            n.children(|c| self.pointers(c, out));
            return;
        };
        let carries = self.carries(&self.types[e.id]);
        // A closure literal's type may be that of the callback it is taken for.
        if !carries.points && !matches!(e.kind, ExprKind::Closure { .. }) {
            return;
        }
        match &e.kind {
            ExprKind::Borrow(m, p) => return self.lent(*m, p, out),
            ExprKind::Closure { .. } => {
                let mut d = Does::default();
                n.children(|c| self.does(c, None, &mut d));
                out.extend(d.reads.iter().map(|&s| (s, false)));
                out.extend(d.writes.iter().map(|&s| (s, true)));
                return;
            }
            ExprKind::Call { caps, .. } => {
                out.extend(
                    caps.iter()
                        .filter_map(|c| Some((self.behind_cap(c)?, true))),
                );
            }
            _ => {}
        }
        if e.is_place() {
            if let Some(x) = root(e).and_then(|x| self.known(x)) {
                let written = carries.code
                    || (self.idx).has_mut_borrow_with(&self.types[e.id], self.tparams.into());
                out.push((Spot::Behind(x, WHOLE), written));
            }
            return;
        }
        n.children(|c| self.pointers(c, out));
    }

    /// `pointers` of a borrow of place `p`.
    fn lent(&self, m: Mutability, p: &Expr, out: &mut Vec<(Spot, bool)>) {
        let Some(x) = root(p).and_then(|x| self.known(x)) else {
            return self.pointers(Child::Expr(p), out);
        };
        let written = m == Mutability::Mut || self.carries(&self.types[p.id]).code;
        let way = self.way(p);
        out.extend(Self::spots(x, &way).into_iter().map(|s| (s, written)));
    }

    /// The spots a write of local `x`'s place at `way` touches.
    fn spots(x: u32, way: &Way<'_>) -> Vec<Spot> {
        match (way.behind, way.shares) {
            (false, _) => vec![Spot::Local(x, way.path), Spot::Behind(x, WHOLE)],
            (true, false) => vec![Spot::Behind(x, way.path)],
            (true, true) => vec![Spot::Behind(x, way.path), Spot::Shared],
        }
    }

    /// Where place `p` is.
    fn way<'e>(&self, p: &'e Expr) -> Way<'e> {
        let mut steps = Vec::new();
        let mut at = p;
        while let ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) | ExprKind::Deref(b, _) =
            &at.kind
        {
            steps.push(at);
            at = b;
        }
        let mut way = Way {
            base: at,
            loaded: Vec::new(),
            behind: false,
            path: WHOLE,
            shares: false,
        };
        // Past a pointer that is no local itself, or a field only a loop names, the path is not
        // followed.
        let mut followed = true;
        for step in steps.into_iter().rev() {
            let (ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) | ExprKind::Deref(b, _)) =
                &step.kind
            else {
                unreachable!("a step of a place");
            };
            let handle = matches!(
                self.types[b.id],
                Ty::Rc(..) | Ty::RRef(..) | Ty::Gen(..) | Ty::Ptr(..)
            );
            let borrow = matches!(self.types[b.id], Ty::Borrow(..));
            // A box is owned with what it holds, but is another where it is replaced.
            if handle || borrow || matches!(self.types[b.id], Ty::Boxed(..)) {
                way.loaded.push((way.behind, way.path));
            }
            if handle || borrow {
                followed &= !way.behind && way.path == WHOLE;
                (way.behind, way.path) = (true, WHOLE);
                way.shares |= handle;
            }
            match &step.kind {
                ExprKind::Field(_, f) if followed => {
                    way.path = self.paths.borrow_mut().field(way.path, f);
                }
                ExprKind::ReflectField(..) => followed = false,
                _ => {}
            }
        }
        way
    }

    /// The spots that hold `s`, nearest first.
    fn up(&self, s: Spot) -> impl Iterator<Item = Spot> + use<> {
        let mut up = Vec::new();
        if let Spot::Local(_, mut path) | Spot::Behind(_, mut path) = s {
            let paths = self.paths.borrow();
            while path != WHOLE {
                path = paths.up[path as usize];
                up.push(match s {
                    Spot::Local(x, _) => Spot::Local(x, path),
                    Spot::Behind(x, _) => Spot::Behind(x, path),
                    _ => s,
                });
            }
        }
        up.into_iter()
    }

    /// Whether a spot of `a` overlaps one of `b`.
    fn overlap(&self, a: &FxSet<Spot>, b: &FxSet<Spot>) -> bool {
        let held = |a: &FxSet<Spot>, b: &FxSet<Spot>| {
            (a.iter()).any(|&s| b.contains(&s) || self.up(s).any(|s| b.contains(&s)))
        };
        held(a, b) || held(b, a)
    }

    /// What a value of type `ty` can carry.
    fn carries(&self, ty: &Ty) -> Carries {
        if let Some(&c) = self.carries.borrow().get(ty) {
            return c;
        }
        let mut c = Carries::default();
        self.carried(ty, &mut FxSet::default(), &mut c);
        self.carries.borrow_mut().insert(ty.clone(), c);
        c
    }

    fn carried(&self, ty: &Ty, seen: &mut FxSet<TyName>, c: &mut Carries) {
        let every = Carries {
            points: true,
            code: true,
            shares: true,
        };
        match ty {
            Ty::Unit | Ty::Int | Ty::Bool | Ty::Char | Ty::Str | Ty::Never | Ty::Error => {}
            Ty::Borrow(_, t, _) => {
                c.points = true;
                self.carried(t, seen, c);
            }
            Ty::Boxed(_, t) | Ty::Slice(t) | Ty::Array(_, t) => self.carried(t, seen, c),
            Ty::Ptr(r, t) => {
                // Storage its struct owns is written through the struct alone.
                c.shares |= r.as_str() != HOME;
                self.carried(t, seen, c);
            }
            Ty::RRef(_, t) | Ty::Gen(_, t) | Ty::Rc(_, _, t) | Ty::Mutex(t) | Ty::Atomic(t) => {
                c.shares = true;
                self.carried(t, seen, c);
            }
            Ty::Named(n, _, args) => {
                // Inside itself a type adds what its arguments bring, which an expansive one
                // (W-Type) grows without end.
                let fields = match seen.insert(n.clone()) {
                    true => self.idx.fields_at(n, args),
                    false => None,
                };
                let parts = fields.as_ref().unwrap_or(args);
                parts.iter().for_each(|t| self.carried(t, seen, c));
            }
            Ty::Param(n) => {
                let owned = (self.tparams.iter()).any(|p| p.name == *n && p.bound.owned);
                *c = Carries {
                    points: c.points || !owned,
                    ..every
                };
            }
            Ty::Fn(_) | Ty::Dyn(..) | Ty::Answer(_) | Ty::Cont(..) => *c = every,
            // The other scalars carry nothing, the other owners what others may share.
            _ if self.idx.is_copy_with(ty, self.tparams.into()) => {}
            _ => c.shares = true,
        }
    }

    /// Whether performing on `cap` only ever ends the program or the code around it: no op of
    /// its effect returns.
    fn only_stops(&self, cap: &CapArg) -> bool {
        let CapArgKind::Name(name) = &cap.kind else {
            return false;
        };
        let effect = self.effects.get(name).and_then(|e| e.as_deref());
        (effect.and_then(|e| self.idx.effect_decl(e)))
            .is_some_and(|e| !e.ops.is_empty() && e.ops.iter().all(|o| o.ret == Ty::Never))
    }

    /// What code handed `caps` does through them.
    fn through_caps(&self, caps: &[CapArg], d: &mut Does) {
        for c in caps {
            if self.only_stops(c) {
                d.stops = true;
                continue;
            }
            d.outside();
            if let Some(s) = self.behind_cap(c) {
                d.reads.push(s);
                d.writes.push(s);
            }
        }
    }

    /// What code handed `args` does through them.
    fn through_args(&self, args: &[Expr], d: &mut Does) {
        let mut to = Vec::new();
        for a in args {
            self.pointers(Child::Expr(a), &mut to);
            if self.carries(&self.types[a.id]).shares {
                d.both([Spot::Shared; 2]);
            }
        }
        for (s, written) in to {
            d.reads.push(s);
            if written {
                d.writes.push(s);
            }
        }
    }

    /// Adds to `d` what `use_` of place `p` does itself, and to `parts` what it evaluates.
    fn place<'e>(&self, p: &'e Expr, use_: Use, d: &mut Does, parts: &mut Vec<Part<'e>>) {
        let mut at = p;
        while let ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) | ExprKind::Deref(b, _) =
            &at.kind
        {
            if let ExprKind::Deref(_, caps) = &at.kind {
                self.through_caps(caps, d);
            }
            at = b;
        }
        let way = self.way(p);
        let ExprKind::Var(x) = &way.base.kind else {
            parts.push(Part::Child(Child::Expr(way.base)));
            return;
        };
        parts.push(Part::Root(x));
        let Some(x) = self.known(x) else {
            return;
        };
        let spot = |behind: bool, path: u32| match behind {
            true => Spot::Behind(x, path),
            false => Spot::Local(x, path),
        };
        // The pointers that lead to the place are read; one behind another may be shared.
        for &(behind, path) in &way.loaded {
            d.reads.push(spot(behind, path));
            if behind {
                d.reads.push(Spot::Shared);
            }
        }
        match use_ {
            Use::Read => {
                if x == SELF {
                    d.reads.push(Spot::State);
                }
                d.reads.push(spot(way.behind, way.path));
                if way.behind {
                    d.reads.push(Spot::Shared);
                }
                // An `&mut` used is lent on.
                if matches!(self.types[p.id], Ty::Borrow(Mutability::Mut, ..)) {
                    d.reads.push(Spot::Behind(x, WHOLE));
                }
            }
            // A borrow lends the place until it is used, so a write of it by a name the body
            // shows conflicts; one through a handle or by a handler around it is not seen.
            Use::Address => d.reads.push(spot(way.behind, way.path)),
            Use::Write => {
                d.writes.extend(Self::spots(x, &way));
                if x == SELF {
                    d.writes.push(Spot::State);
                }
            }
        }
    }

    /// Adds to `d` what `e` does itself, apart from what it evaluates, which `parts` takes.
    fn own<'e>(&self, e: &'e Expr, d: &mut Does, parts: &mut Vec<Part<'e>>) {
        if matches!(&e.kind, ExprKind::Var(x) if self.idx.variant(x).is_some()) {
            return;
        }
        if (self.idx).needs_drop_with(&self.types[e.id], self.tparams.into()) {
            d.writes.push(Spot::Made);
        }
        if matches!(
            e.kind,
            ExprKind::Var(_)
                | ExprKind::Field(..)
                | ExprKind::ReflectField(..)
                | ExprKind::Deref(..)
        ) {
            return self.place(e, Use::Read, d, parts);
        }
        match &e.kind {
            ExprKind::Borrow(_, p) => return self.place(p, Use::Address, d, parts),
            ExprKind::Match {
                mode: MatchMode::Borrow(_),
                scrutinee,
                arms,
            } => {
                self.place(scrutinee, Use::Address, d, parts);
                parts.extend(arms.iter().map(|a| Part::Child(Child::Expr(&a.body))));
                return;
            }
            ExprKind::Assign(p, v) => {
                parts.push(Part::Child(Child::Expr(v)));
                return self.place(p, Use::Write, d, parts);
            }
            // A closure yields itself: what it does is done where it is called.
            ExprKind::Closure { .. } => return,
            ExprKind::Call {
                callee, caps, args, ..
            } if self.idx.variant(callee).is_none() => {
                d.runs = true;
                if self.idx.fn_decl(callee).is_some() || self.idx.extern_decl(callee).is_some() {
                    d.both([Spot::World; 2]);
                } else if Builtin::from_name(callee).is_none() {
                    // A closure, or a callback handed in.
                    d.outside();
                    d.stops = true;
                    if let Some(x) = self.known(callee) {
                        d.both([Spot::Behind(x, WHOLE); 2]);
                    }
                }
                self.through_caps(caps, d);
                self.through_args(args, d);
            }
            ExprKind::Perform { cap, args, .. } => {
                d.runs = true;
                d.both([Spot::World; 2]);
                let cap = CapArg {
                    kind: CapArgKind::Name(cap.clone()),
                    span: e.span,
                };
                self.through_caps(&[cap], d);
                self.through_args(args, d);
            }
            ExprKind::New { cap, .. } | ExprKind::Dyn { cap, .. } => {
                self.through_caps(std::slice::from_ref(cap), d);
            }
            ExprKind::Event(_) => d.both([Spot::World; 2]),
            ExprKind::With { caps, .. } | ExprKind::WithCanon { caps, .. } => {
                d.both([Spot::World; 2]);
                self.through_caps(caps, d);
            }
            ExprKind::Destroy { var, .. } | ExprKind::Discard(var) | ExprKind::Forget(var) => {
                d.outside();
                if let Some(x) = self.known(var) {
                    d.both([Spot::Local(x, WHOLE), Spot::Behind(x, WHOLE)]);
                }
            }
            ExprKind::Activate { .. }
            | ExprKind::Par { .. }
            | ExprKind::Resume(..)
            | ExprKind::Cancel(_) => d.outside(),
            ExprKind::Abort(_)
            | ExprKind::Return(_)
            | ExprKind::Break(..)
            | ExprKind::Continue(_) => (d.stops, d.leaves) = (true, true),
            _ => {}
        }
        Child::Expr(e).children(|c| parts.push(Part::Child(c)));
    }

    /// The length of `view` is read when the view is taken.
    fn measure(&self, view: &Expr, d: &mut Does) {
        let p = match &view.kind {
            ExprKind::Borrow(_, p) => p,
            _ => view,
        };
        self.place(p, Use::Read, d, &mut Vec::new());
    }

    /// Adds to `d` all that evaluating `n` does, with what the temporaries it uses did when
    /// `temps` has them.
    fn does(&self, n: Child<'_>, temps: Option<&Temps<'_, '_>>, d: &mut Does) {
        let Child::Expr(e) = n else {
            n.children(|c| self.does(c, temps, d));
            return;
        };
        let mut parts = Vec::new();
        self.own(e, d, &mut parts);
        for p in parts {
            match p {
                Part::Child(c) => self.does(c, temps, d),
                Part::Root(x) => {
                    if let Some((_, init)) = temps.and_then(|t| t.get(x)) {
                        self.does(Child::Expr(init), temps, d);
                    }
                }
            }
        }
    }

    /// `spots` with what each reaches: what it can write, where `written`.
    fn reached(&self, spots: &[Spot], written: bool) -> FxSet<Spot> {
        let mut all = FxSet::default();
        let mut left = spots.to_vec();
        while let Some(s) = left.pop() {
            if all.insert(s)
                && let Spot::Behind(x, _) = s
            {
                let held = self.held[x as usize].iter();
                left.extend(held.filter(|(_, w)| *w || !written).map(|&(s, _)| s));
            }
        }
        all
    }

    /// Whether evaluating `a` can change what evaluating `b` yields or does, or the reverse.
    fn apart(&self, a: &Does, b: &Does) -> bool {
        let wrote = [self.reached(&a.writes, true), self.reached(&b.writes, true)];
        let read = [self.reached(&a.reads, false), self.reached(&b.reads, false)];
        self.overlap(&wrote[0], &wrote[1])
            || self.overlap(&wrote[0], &read[1])
            || self.overlap(&read[0], &wrote[1])
            || a.stops && (b.stops || !wrote[1].is_empty())
            || b.stops && !wrote[0].is_empty()
            || a.leaves && b.runs
            || b.leaves && a.runs
    }

    /// Opens an operand's node.
    fn open(w: &mut Walk<'_, '_>, e: &Expr, binds: bool) -> usize {
        let n = w.nodes.len();
        w.nodes.push(Node {
            id: e.id,
            whole: n,
            log: (w.log.len(), w.log.len()),
            done: false,
            binds,
        });
        n
    }

    /// Visits `e` in written order; `binds`, whether it is an operand, not a statement.
    fn walk<'e>(&self, e: &'e Expr, binds: bool, w: &mut Walk<'_, 'e>) -> usize {
        // Nothing left is evaluated ahead of anything.
        if w.left == 0 {
            return usize::MAX;
        }
        if let Some(of) = w.lengths.get(&e.id) {
            self.meet(of, w);
        }
        let binds = binds && !matches!(self.types[e.id], Ty::Fn(_));
        let n = Self::open(w, e, binds);
        let mut own = Does::default();
        let mut parts = Vec::new();
        self.own(e, &mut own, &mut parts);
        if let ExprKind::Closure { .. } = e.kind {
            self.meet_in(Child::Expr(e), w);
        }
        let mut inner = Vec::new();
        // `place op= e` evaluates `e` before it reads the place.
        if let ExprKind::Assign(p, v) = &e.kind
            && let Some((again, x)) = compound(p, v)
        {
            self.own(v, &mut own, &mut Vec::new());
            parts[0] = Part::Child(Child::Expr(again));
            inner.push(self.walk(x, true, w));
        }
        let view = open_range(e).map(|(view, ..)| view);
        for p in parts {
            match p {
                Part::Root(x) => self.meet(x, w),
                Part::Child(Child::Expr(x)) => {
                    let i = self.walk(x, true, w);
                    inner.push(i);
                    if i != usize::MAX && view.is_some_and(|v| std::ptr::eq(v, x)) {
                        let mut length = Does::default();
                        self.measure(x, &mut length);
                        self.enter(i, &length, w);
                        w.nodes[i].log.1 = w.log.len();
                    }
                }
                Part::Child(Child::Block(b)) => {
                    // What a `let` of a plain block is given is an operand too, where it names
                    // no local of the block: `{ let __b1 = f(); let __b2 = __b0; … }`.
                    let plain = matches!(e.kind, ExprKind::Block(_));
                    let mut own: Vec<&str> = Vec::new();
                    for s in &b.stmts {
                        let (init, binds) = match s {
                            Stmt::Let { name, init, .. } => {
                                let free = plain && !names_any(Child::Expr(init), &own);
                                own.push(name);
                                (init, free)
                            }
                            Stmt::Expr(x) => (x, false),
                        };
                        inner.push(self.walk(init, binds, w));
                    }
                    if let Some(t) = &b.tail {
                        inner.push(self.walk(t, false, w));
                    }
                }
            }
        }
        for i in inner {
            if i != usize::MAX && !w.nodes[i].done {
                w.nodes[i].whole = n;
            }
        }
        self.enter(n, &own, w);
        w.nodes[n].log.1 = w.log.len();
        n
    }

    /// Logs what `n` does itself.
    fn enter(&self, n: usize, d: &Does, w: &mut Walk<'_, '_>) {
        if d.reads.is_empty() && d.writes.is_empty() && !d.stops && !d.runs {
            return;
        }
        let at = w.log.len();
        let entry = Entry {
            node: n,
            reads: self.reached(&d.reads, false),
            writes: self.reached(&d.writes, true),
            stops: d.stops,
            runs: d.runs,
            leaves: d.leaves,
        };
        for &s in &entry.reads {
            w.readers.add(s, self.up(s), at);
        }
        for &s in &entry.writes {
            w.writers.add(s, self.up(s), at);
        }
        if d.stops {
            w.stoppers.push_back(at);
        }
        if !d.writes.is_empty() {
            w.changers.push_back(at);
        }
        if d.runs {
            w.runners.push_back(at);
        }
        if d.leaves {
            w.leavers.push_back(at);
        }
        w.log.push(entry);
    }

    /// Meets the temporaries a closure names.
    fn meet_in<'e>(&self, n: Child<'e>, w: &mut Walk<'_, 'e>) {
        if let Child::Expr(e) = n
            && let ExprKind::Var(x) = &e.kind
        {
            self.meet(x, w);
        }
        n.children(|c| self.meet_in(c, w));
    }

    /// Adds to `out` the entries before those of `log` that are `apart` from one of them. Each is
    /// evaluated ahead from here on, so no list keeps it. What is evaluated ahead already, a
    /// temporary or what was bound for one, moves nothing more.
    fn clashes(&self, log: (usize, usize), w: &mut Walk<'_, '_>, out: &mut Vec<usize>) {
        let (before, end) = log;
        for at in before..end {
            let top = w.whole(w.log[at].node);
            if w.nodes[top].done {
                continue;
            }
            let entry = &w.log[at];
            for &s in entry.reads.iter().chain(&entry.writes) {
                w.writers.take(s, self.up(s), before, out);
            }
            for &s in &entry.writes {
                w.readers.take(s, self.up(s), before, out);
            }
            if entry.stops {
                take_before(&mut w.changers, before, out);
            }
            if entry.stops || !entry.writes.is_empty() {
                take_before(&mut w.stoppers, before, out);
            }
            if entry.runs {
                take_before(&mut w.leavers, before, out);
            }
            if entry.leaves {
                take_before(&mut w.runners, before, out);
            }
        }
    }

    /// The first use of `name`, if it is a temporary: its value is evaluated here, before the
    /// statement, so what was written before it and is `apart` from it is bound first, and what
    /// was written before that and is `apart` from that.
    fn meet<'e>(&self, name: &str, w: &mut Walk<'_, 'e>) {
        let Some(&(k, init)) = w.temps.get(name) else {
            return;
        };
        if std::mem::replace(&mut w.met[k], true) {
            return;
        }
        let from = w.log.len();
        let n = self.walk(init, false, w);
        w.left -= 1;
        let mut hit: Vec<usize> = Vec::new();
        self.clashes((from, w.log.len()), w, &mut hit);
        let mut bound = Vec::new();
        while let Some(at) = hit.pop() {
            let top = w.whole(w.log[at].node);
            if w.nodes[top].done {
                continue;
            }
            if w.nodes[top].binds {
                self.clashes(w.nodes[top].log, w, &mut hit);
                bound.push(top);
            }
            w.nodes[top].done = true;
        }
        // In written order.
        bound.sort_unstable();
        let binds = bound.iter().map(|&top| Step::Bind(w.nodes[top].id));
        w.steps.extend(binds);
        if n != usize::MAX {
            w.nodes[n].done = true;
        }
        w.steps.push(Step::Temp(k));
    }

    /// Orders every statement under `n`.
    fn node(&mut self, mut n: ChildMut<'_>) {
        n.reborrow().children(|c| self.node(c));
        if let ChildMut::Block(b) = n {
            self.block(b);
        }
    }

    /// `value_first` for each expression of a statement, those of a block in it aside, which
    /// were its statements'.
    fn values_first(&mut self, e: &mut Expr) {
        // What a place is read through stays the call it is.
        let through = matches!(
            e.kind,
            ExprKind::Deref(..)
                | ExprKind::Field(..)
                | ExprKind::Match {
                    mode: MatchMode::Borrow(_),
                    ..
                }
        );
        let mut first = true;
        ChildMut::Expr(e).children(|c| {
            if let ChildMut::Expr(x) = c {
                self.values_first(x);
                if !(through && first) {
                    self.inner_first(x);
                }
            }
            first = false;
        });
        self.value_first(e);
    }

    fn block(&mut self, b: &mut Block) {
        let stmts = std::mem::take(&mut b.stmts);
        let mut out = Vec::with_capacity(stmts.len());
        let mut run = Vec::new();
        for mut s in stmts {
            if temp_let(&s).is_some() {
                run.push(s);
                continue;
            }
            let (Stmt::Let { init: e, .. } | Stmt::Expr(e)) = &mut s;
            self.statement(std::mem::take(&mut run), e, &mut out);
            out.push(s);
        }
        match &mut b.tail {
            Some(t) => self.statement(run, t, &mut out),
            None => out.extend(run),
        }
        b.stmts = out;
    }

    fn statement(&mut self, mut run: Vec<Stmt>, e: &mut Expr, out: &mut Vec<Stmt>) {
        let from = out.len();
        let mut lengths = HashMap::new();
        lift_lengths(e, &mut run, &mut lengths);
        let mut k = 0;
        while k < run.len() {
            let (Stmt::Let { init, .. } | Stmt::Expr(init)) = &mut run[k];
            let mut x = Expr {
                kind: std::mem::replace(&mut init.kind, ExprKind::Unit),
                ..*init
            };
            lift_lengths(&mut x, &mut run, &mut lengths);
            let (Stmt::Let { init, .. } | Stmt::Expr(init)) = &mut run[k];
            *init = x;
            k += 1;
        }
        self.written(run, &lengths, e, out);
        for s in &mut out[from..] {
            let (Stmt::Let { init, .. } | Stmt::Expr(init)) = s;
            self.values_first(init);
            self.inner_first(init);
        }
        self.values_first(e);
        self.inner_first(e);
    }

    /// Pushes `run`, the temporaries of the statement `e`, to `out` in written order, each after
    /// the operands bound for it.
    fn written(
        &mut self,
        run: Vec<Stmt>,
        lengths: &HashMap<ExprId, String>,
        e: &mut Expr,
        out: &mut Vec<Stmt>,
    ) {
        let (steps, met, late) = {
            let temps: Temps<'_, '_> = (run.iter().enumerate())
                .filter_map(|(k, s)| temp_let(s).map(|(n, init)| (n, (k, init))))
                .collect();
            let mut late = HashSet::new();
            self.late_lows(Child::Expr(e), &temps, &mut late);
            for s in &run {
                if let Some((_, init)) = temp_let(s) {
                    self.late_lows(Child::Expr(init), &temps, &mut late);
                }
            }
            let mut w = Walk {
                temps: &temps,
                lengths,
                met: vec![false; run.len()],
                left: run.len(),
                nodes: Vec::new(),
                log: Vec::new(),
                readers: Touched::default(),
                writers: Touched::default(),
                stoppers: VecDeque::new(),
                changers: VecDeque::new(),
                runners: VecDeque::new(),
                leavers: VecDeque::new(),
                steps: Vec::new(),
            };
            if !run.is_empty() {
                self.walk(e, false, &mut w);
            }
            (w.steps, w.met, late)
        };
        let mut run: Vec<Option<Stmt>> = run.into_iter().map(Some).collect();
        let used = match late.is_empty() {
            true => HashSet::new(),
            false => temps_in(run.iter().flatten(), e),
        };
        // The operands to bind, by id, then each with its `let`.
        let mut binds: HashMap<ExprId, Option<Stmt>> = (steps.iter())
            .filter_map(|s| match s {
                Step::Bind(id) => Some((*id, None)),
                Step::Temp(_) => None,
            })
            .collect();
        if !(binds.is_empty() && late.is_empty()) {
            for s in run.iter_mut().flatten() {
                let (Stmt::Let { init, .. } | Stmt::Expr(init)) = s;
                self.replace(init, &mut binds, &late);
            }
            self.replace(e, &mut binds, &late);
        }
        let from = out.len();
        // A temporary nothing evaluated names keeps its place among the others.
        let mut unmet = (0..run.len()).filter(|&k| !met[k]).peekable();
        for s in steps {
            match s {
                Step::Bind(id) => out.extend(binds.remove(&id).flatten()),
                Step::Temp(k) => {
                    while let Some(u) = unmet.next_if(|&u| u < k) {
                        out.extend(run[u].take());
                    }
                    out.extend(run[k].take());
                }
            }
        }
        for u in unmet {
            out.extend(run[u].take());
        }
        if used.is_empty() {
            return;
        }
        // The temporary of a base read again goes with the reading.
        let left = temps_in(&out[from..], e);
        let mut at = 0;
        out.retain(|s| {
            at += 1;
            at <= from || temp_let(s).is_none_or(|(n, _)| !used.contains(n) || left.contains(n))
        });
    }

    /// Puts a name in place of each operand of `binds` under `e`, itself included, with its
    /// `let`, and orders each range of `late`.
    fn replace(
        &mut self,
        e: &mut Expr,
        binds: &mut HashMap<ExprId, Option<Stmt>>,
        late: &HashSet<ExprId>,
    ) {
        fn go(
            order: &mut Order<'_, '_>,
            n: ChildMut<'_>,
            binds: &mut HashMap<ExprId, Option<Stmt>>,
            late: &HashSet<ExprId>,
        ) {
            match n {
                ChildMut::Expr(e) => order.replace(e, binds, late),
                ChildMut::Block(b) => {
                    // An operand lowering bound in the block is bound ahead as it is: were it
                    // moved back in, an exit would drop it before what was made after it.
                    let bound = |s: &Stmt| match s {
                        Stmt::Let { name, init, .. } if is_operand(name) => {
                            binds.contains_key(&init.id).then_some(init.id)
                        }
                        _ => None,
                    };
                    let mut ahead = Vec::new();
                    if b.stmts.iter().any(|s| bound(s).is_some()) {
                        for s in std::mem::take(&mut b.stmts) {
                            match bound(&s) {
                                Some(id) => ahead.push((id, s)),
                                None => b.stmts.push(s),
                            }
                        }
                    }
                    for (id, mut s) in ahead {
                        let (Stmt::Let { init, .. } | Stmt::Expr(init)) = &mut s;
                        ChildMut::Expr(init).children(|c| go(order, c, binds, late));
                        if late.contains(&id) {
                            order.view_first(init);
                        }
                        binds.insert(id, Some(s));
                    }
                    ChildMut::Block(b).children(|c| go(order, c, binds, late));
                }
            }
        }
        ChildMut::Expr(e).children(|c| go(self, c, binds, late));
        let id = e.id;
        if late.contains(&id) {
            self.view_first(e);
        }
        if let Some(bind) = binds.get_mut(&id) {
            *bind = Some(self.bind(e));
        }
    }

    /// `let __oN = e;`, with `__oN` in `e`'s place.
    fn bind(&mut self, e: &mut Expr) -> Stmt {
        let (span, ty) = (e.span, self.types[e.id].clone());
        self.next += 1;
        let name = format!("__o{}", self.next);
        let var = self.mk(ExprKind::Var(name.clone()), ty.clone(), span);
        let init = std::mem::replace(e, var);
        Stmt::Let {
            name,
            ty: temp_annotation(&ty, &init),
            ty_span: span,
            init,
            span,
        }
    }

    fn mk(&mut self, kind: ExprKind, ty: Ty, span: Span) -> Expr {
        let id = self.ids.expr();
        self.types.push(id, ty);
        Expr { kind, span, id }
    }

    /// `e` as `{ stmts e }`.
    fn after(&mut self, stmts: Vec<Stmt>, e: &mut Expr) {
        let (span, ty) = (e.span, self.types[e.id].clone());
        let block = Block {
            stmts,
            tail: Some(Box::new(take_expr(e))),
            span,
            end: span,
            id: self.ids.block(),
        };
        *e = self.mk(ExprKind::Block(block), ty, span);
    }

    /// Whether `x`, written first, must be evaluated before `ahead`, which stands before it.
    fn must_precede(&self, x: &Expr, ahead: &Expr) -> bool {
        let (mut a, mut b) = (Does::default(), Does::default());
        self.does(Child::Expr(x), None, &mut a);
        // Nothing done, nothing changed: the common `i += 1`.
        if a.writes.is_empty() && !a.stops && !a.leaves {
            return false;
        }
        self.does(Child::Expr(ahead), None, &mut b);
        self.apart(&a, &b)
    }

    /// What an operand that lends `&mut` lends, and the pointers that lead there: `&mut p`, or a
    /// place holding an `&mut`, which is lent on. None past a handle, where others may write.
    fn lends(&self, e: &Expr) -> Option<(FxSet<Spot>, FxSet<Spot>)> {
        let (p, on) = match &e.kind {
            ExprKind::Borrow(Mutability::Mut, p) => (&**p, false),
            _ if e.is_place() && matches!(self.types[e.id], Ty::Borrow(Mutability::Mut, ..)) => {
                (e, true)
            }
            _ => return None,
        };
        let x = self.known(root(p)?)?;
        let way = self.way(p);
        if way.shares {
            return None;
        }
        let spot = |(behind, path): (bool, u32)| match behind {
            true => Spot::Behind(x, path),
            false => Spot::Local(x, path),
        };
        let mut leads: FxSet<Spot> = way.loaded.iter().copied().map(spot).collect();
        let place = spot((way.behind, way.path));
        let lent = match on {
            true => {
                leads.insert(place);
                Spot::Behind(x, WHOLE)
            }
            false => place,
        };
        Some((FxSet::from_iter([lent]), leads))
    }

    /// `f(b, g(b))` with `b` an `&mut`: a call lends `b` once its operands are values, so an
    /// operand that writes what an earlier one lends is bound ahead, `{ let __oN = g(b); f(b,
    /// __oN) }`, and with it each written earlier that it could change in turn. The operand that
    /// lends yields the same address after it, unless it writes a pointer that leads there.
    fn inner_first(&mut self, e: &mut Expr) {
        let (ExprKind::Call { args, .. } | ExprKind::Perform { args, .. }) = &e.kind else {
            return;
        };
        let lent: Vec<_> = args.iter().map(|a| self.lends(a)).collect();
        let Some(first) = lent.iter().position(Option::is_some) else {
            return;
        };
        let mut ahead: Vec<(usize, Does)> = Vec::new();
        for k in (0..args.len()).rev() {
            let mut d = Does::default();
            self.does(Child::Expr(&args[k]), None, &mut d);
            if let Some((_, leads)) = &lent[k] {
                let moves =
                    |(_, a): &(usize, Does)| self.overlap(&self.reached(&a.writes, true), leads);
                if ahead.iter().any(moves) {
                    return;
                }
                continue;
            }
            let writes = self.reached(&d.writes, true);
            let inner = k > first
                && (lent[..k].iter().flatten()).any(|(lent, _)| self.overlap(&writes, lent));
            if inner || ahead.iter().any(|(_, a)| self.apart(a, &d)) {
                // A borrow of what is written is refused where it stands.
                if matches!(self.types[args[k].id], Ty::Borrow(..) | Ty::Fn(_)) {
                    return;
                }
                ahead.push((k, d));
            }
        }
        if ahead.is_empty() {
            return;
        }
        let (ExprKind::Call { args, .. } | ExprKind::Perform { args, .. }) = &mut e.kind else {
            unreachable!("a call");
        };
        let binds = (ahead.iter().rev()).map(|&(k, _)| self.bind(&mut args[k]));
        let binds = binds.collect();
        self.after(binds, e);
    }

    /// `place op= x` reads the place after `x`, and `*g = x` on a `Gen` checks `g` after it.
    fn value_first(&mut self, e: &mut Expr) {
        match &mut e.kind {
            ExprKind::Assign(p, v) => {
                if !compound(p, v).is_some_and(|(again, x)| self.must_precede(x, again)) {
                    return;
                }
                let x = match &mut v.kind {
                    ExprKind::Binary(_, _, x) => &mut **x,
                    ExprKind::If(_, t, f) => {
                        let other = f.tail.as_deref_mut().expect("an operand");
                        match other.is_literal() {
                            true => t.tail.as_deref_mut().expect("an operand"),
                            false => other,
                        }
                    }
                    ExprKind::Call { args, .. } => &mut args[1],
                    _ => unreachable!("an operator"),
                };
                let bind = self.bind(x);
                self.after(vec![bind], v);
            }
            ExprKind::Call { callee, args, .. }
                if callee == "gen_set"
                    && args.len() == 2
                    && self.must_precede(&args[1], &args[0]) =>
            {
                let bind = self.bind(&mut args[1]);
                self.after(vec![bind], e);
            }
            _ => {}
        }
    }

    /// Notes in `late` each range without an end under `n`, blocks aside, whose low bound can
    /// change the length read again after it.
    fn late_lows(&self, n: Child<'_>, temps: &Temps<'_, '_>, late: &mut HashSet<ExprId>) {
        let Child::Expr(e) = n else {
            return;
        };
        if let Some((_, low, len)) = open_range(e) {
            let (mut a, mut b) = (Does::default(), Does::default());
            self.does(Child::Expr(low), Some(temps), &mut a);
            self.does(Child::Expr(len), None, &mut b);
            b.stops = false;
            if self.apart(&a, &b) {
                late.insert(e.id);
            }
        }
        n.children(|c| self.late_lows(c, temps, late));
    }

    /// Range `e` without an end as `{ let __oN = VIEW; let __oM = __oN.len; slice(__oN, low,
    /// __oM) }`.
    fn view_first(&mut self, e: &mut Expr) {
        let ExprKind::Call { args, .. } = &mut e.kind else {
            unreachable!("a range is a call");
        };
        let view = self.bind(&mut args[0]);
        let base = self.reborrow(&args[0], Mutability::Shared);
        match (&mut args[2].kind, base.kind) {
            (ExprKind::Call { args, .. }, kind) => args[0] = Expr { kind, ..base },
            // The field of the view itself, not of a borrow made of it.
            (len, ExprKind::Borrow(_, view)) => *len = ExprKind::Field(view, "len".to_string()),
            (len, kind) => {
                *len = ExprKind::Field(Box::new(Expr { kind, ..base }), "len".to_string());
            }
        }
        let len = self.bind(&mut args[2]);
        args[0] = self.reborrow(&args[0], Mutability::Mut);
        self.after(vec![view, len], e);
    }

    /// `&*view` (`&mut *view`), `view` a local holding a borrow; a shared one is `view` itself.
    fn reborrow(&mut self, view: &Expr, m: Mutability) -> Expr {
        let ty = self.types[view.id].clone();
        let again = self.mk(view.kind.clone(), ty.clone(), view.span);
        let Ty::Borrow(Mutability::Mut, inner, _) = ty else {
            return again;
        };
        let deref = self.mk(
            ExprKind::Deref(Box::new(again), Vec::new()),
            (*inner).clone(),
            view.span,
        );
        self.mk(
            ExprKind::Borrow(m, Box::new(deref)),
            Ty::Borrow(m, inner, None),
            view.span,
        )
    }
}

/// The view, the low bound and the length of a range without an end, whose length lowering
/// wrote at the range's own span: no operand the program wrote is as long as the range it is in.
fn open_range(e: &Expr) -> Option<(&Expr, &Expr, &Expr)> {
    let ExprKind::Call { callee, args, .. } = &e.kind else {
        return None;
    };
    let range = matches!(
        callee.as_str(),
        "slice"
            | "slice_mut"
            | "Buf__std__buf__slice"
            | "Buf__std__buf__slice_checked"
            | "Buf__std__buf__slice_mut"
            | "Buf__std__buf__slice_mut_checked"
            | "range__std__slice"
            | "range_checked__std__slice"
            | "range_mut__std__slice"
            | "range_mut_checked__std__slice"
    );
    let ([view, low, len], true) = (&args[..], range) else {
        return None;
    };
    (len.span == e.span && low.span != e.span).then_some((view, low, len))
}

/// Whether a variable under `n` has one of `names`.
fn names_any(n: Child<'_>, names: &[&str]) -> bool {
    if names.is_empty() {
        return false;
    }
    if let Child::Expr(Expr {
        kind: ExprKind::Var(x),
        ..
    }) = n
        && names.contains(&x.as_str())
    {
        return true;
    }
    let mut found = false;
    n.children(|c| found = found || names_any(c, names));
    found
}

/// The names of the temporaries `stmts` and `e` use.
fn temps_in<'s>(stmts: impl IntoIterator<Item = &'s Stmt>, e: &Expr) -> HashSet<String> {
    fn go(n: Child<'_>, out: &mut HashSet<String>) {
        if let Child::Expr(e) = n
            && let ExprKind::Var(x) = &e.kind
            && is_temp(x)
        {
            out.insert(x.clone());
        }
        n.children(|c| go(c, out));
    }
    let mut out = HashSet::new();
    for s in stmts {
        let (Stmt::Let { init, .. } | Stmt::Expr(init)) = s;
        go(Child::Expr(init), &mut out);
    }
    go(Child::Expr(e), &mut out);
    out
}
