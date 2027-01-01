//! Associated rows (design decision 74, research/closure-rows.md §4, surface.md §10): `row E;`
//! in a trait, `T::E` in rows. Core W keeps one row per trait effect, so each row a program
//! instantiates is its own trait effect (`Tr__row_…`). An item generic in a row is lowered once
//! at stand-in rows, one effect per row it names with one `fallible` op and no handler, which
//! the checker judges once; `instantiate` then copies it at each row the program reaches,
//! renaming each trait effect to its row's instance and supplying each stand-in capability's
//! place with one capability per effect of the row. An impl's copies are one per row `ρ`, every
//! row its parameters have taken as `ρ`, so `canon` declarations stay one per trait instance and
//! type; a function's are one per tuple of its parameters' rows.

use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::Write;

use super::Prefix;
use super::env::Env;
use super::env::layered::Layered;
use super::env::rows::{Row, RowImpl, norm};
use crate::syntax::{
    Block, BoundDecl, CanonDecl, CapArg, CapArgKind, CapParam, Child, ChildMut, Expr, ExprKind,
    FileId, FnDecl, HandlerDecl, ItemId, Kind, OpDecl, Program, Span, SpansMut, Ty, TypeParam,
};

/// The Core W name of the trait a written bound names, when it has an associated row.
fn row_trait(env: &mut Env, tr: &crate::surface::read::ast::QualName) -> Option<String> {
    let file = tr.name.span.file;
    let core = (env.lookup_qual(file, tr)).or_else(|| {
        let c = super::closure::fn_core(&tr.name.name).filter(|_| tr.module.is_empty())?;
        Some(c.to_string())
    })?;
    env.rows.has_row(&core).then_some(core)
}

/// The type parameters of `tps` bounded by a trait with an associated row, with that trait.
pub fn row_params(
    env: &mut Env,
    tps: &[crate::surface::read::ast::TParam],
) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for tp in tps {
        let crate::surface::read::ast::TParamKind::Type(bounds) = &tp.kind else {
            continue;
        };
        for b in bounds {
            if let crate::surface::read::ast::TBound::Trait(tr, ..) = b
                && let Some(core) = row_trait(env, tr)
            {
                out.push((tp.name.name.clone(), core));
                break;
            }
        }
    }
    out
}

/// The Core W name of `trait_`'s instance at row `row`: the trait's own at the empty row.
pub fn inst_name(trait_: &str, row: &Row) -> String {
    if row.is_empty() {
        return trait_.to_string();
    }
    format!("{trait_}__row_{}", mangle(row))
}

fn mangle(row: &Row) -> String {
    row.join("_")
}

/// Whether an op whose row holds `row` has an A edge (decision 499); each effect's answer is
/// kept in `memo`, so the ops of one effect are scanned once per instance, not once per op.
fn aborts<'a>(env: &Env, row: &'a [(String, Span)], memo: &mut HashMap<&'a str, bool>) -> bool {
    row.iter().any(|(e, _)| {
        *memo.entry(e).or_insert_with(|| {
            (env.decls.effect(e)).is_some_and(|ed| ed.ops.iter().any(|o| o.kind.edges().a))
        })
    })
}

/// The ops of `trait_`'s instance at `row`: each naming `Self::E` holds the row after its own.
pub fn inst_ops(env: &Env, trait_: &str, row: &Row) -> Vec<OpDecl> {
    let Some(base) = env.decls.effect(trait_) else {
        return Vec::new();
    };
    let uses = env.rows.uses_row(trait_);
    let mut ops = base.ops.clone();
    let mut aborting = HashMap::new();
    for (i, op) in ops.iter_mut().enumerate() {
        if !uses.is_some_and(|u| u.get(i).copied().unwrap_or(false)) {
            continue;
        }
        let r = op.row.get_or_insert_with(Vec::new);
        let mut held: HashSet<String> = r.iter().map(|(x, _)| x.clone()).collect();
        for e in row {
            if held.insert(e.clone()) {
                r.push((e.clone(), op.span));
            }
        }
        // Each op's row is its own: the memo is per effect, and effects' ops do not change.
        if aborts(env, r, &mut aborting) {
            op.kind = Kind::Fallible;
        }
    }
    ops
}

/// The trait row of `trait_`'s instance at `row`, in Core W's order (its ops' rows, first
/// written): an installation supplies one capability per effect, in this order.
pub fn inst_trait_row(env: &Env, trait_: &str, row: &Row) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for op in inst_ops(env, trait_, row) {
        for (e, _) in op.row.iter().flatten() {
            if !out.contains(e) {
                out.push(e.clone());
            }
        }
    }
    out
}

/// A capability parameter of `effect`, its default bound filled as a function row's is.
fn row_cap(env: &Env, name: String, effect: &str, span: Span, fn_row: bool) -> CapParam {
    let mut bound = BoundDecl::default();
    if fn_row && let Some(d) = env.decls.effect_default(effect) {
        bound.attrs.extend_from_slice(&d.attrs);
        bound.opt_in.clone_from(&d.opt_in);
    }
    CapParam {
        name,
        effect: effect.to_string(),
        region: None,
        bound,
        span,
        binder: None,
        effect_args: Vec::new(),
        reserve: false,
    }
}

/// The capability names `b` uses: performs' receivers and capability arguments.
pub fn caps_used(b: &crate::syntax::Block, out: &mut HashSet<String>) {
    crate::check::walk_block(b, &mut |e: &Expr| {
        let mut arg = |c: &CapArg| {
            if let CapArgKind::Name(n) = &c.kind {
                out.insert(n.clone());
            }
        };
        match &e.kind {
            ExprKind::Perform { cap, .. } | ExprKind::Par { cap, .. } => {
                out.insert(cap.clone());
            }
            ExprKind::Call { caps, .. }
            | ExprKind::With { caps, .. }
            | ExprKind::WithCanon { caps, .. }
            | ExprKind::Deref(_, caps) => caps.iter().for_each(&mut arg),
            ExprKind::Destroy { caps: Some(cs), .. } => cs.iter().for_each(&mut arg),
            ExprKind::New { cap, .. } | ExprKind::Dyn { cap, .. } => arg(cap),
            _ => {}
        }
    });
}

/// One copy to make: a function at a tuple of rows, or an impl's handler at a row.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Want {
    Fn(String, Vec<Row>),
    Impl(String, String, Row),
}

/// A canonical impl an item needs of one of its type parameters at another row than its bound's:
/// a closure that calls `f: F` and allocates has the row `{Alloc, F::E}`, and its impl's copy
/// takes `F` at that. The item's `F` is bounded by it too, and each item that uses it supplies it.
#[derive(Clone, PartialEq)]
struct Need {
    tparam: String,
    trait_: String,
    row: Row,
}

/// A use of an item by `by`, the arguments of its type parameters `sub`, at `at`.
#[derive(Clone)]
struct User {
    by: String,
    sub: Vec<(String, Ty)>,
    at: Span,
}

/// How one item is rewritten: the rows its type parameters have as lowered (`cur0`) and in
/// the copy (`cur1`), what each stand-in becomes (`sigma`), and what each stand-in capability
/// becomes, per effect (`caps`).
struct Rewrite<'a> {
    cur0: &'a HashMap<String, Row>,
    cur1: HashMap<String, Row>,
    sigma: HashMap<String, Row>,
    caps: HashMap<String, Vec<(String, String)>>,
}

impl Rewrite<'_> {
    /// The capability standing for `e` where `c`, a stand-in's, stood.
    fn expand(&self, c: &CapArg, e: &str) -> Option<CapArg> {
        let CapArgKind::Name(n) = &c.kind else {
            return None;
        };
        let (_, name) = self.caps.get(n)?.iter().find(|(x, _)| x == e)?;
        Some(CapArg {
            kind: CapArgKind::Name(name.clone()),
            span: c.span,
        })
    }

    /// The capabilities of `new`, from `old`'s, which supplied `old` in its order.
    fn remap(&self, old: &[String], caps: &[CapArg], new: &[String]) -> Vec<CapArg> {
        let mut out = Vec::new();
        for e in new {
            let kept = (old.iter().zip(caps))
                .find(|(o, _)| *o == e && !self.sigma.contains_key(*o))
                .map(|(_, c)| c.clone());
            let found = kept.or_else(|| {
                (old.iter().zip(caps))
                    .filter(|(o, _)| self.sigma.get(*o).is_some_and(|r| r.contains(e)))
                    .find_map(|(_, c)| self.expand(c, e))
            });
            out.extend(found);
        }
        out
    }
}

/// What `instantiate` leaves the instantiation of a later set of files (`items::Lowering`):
/// the row-generic functions, and the handlers and `canon`s of impls with rows, as lowered,
/// each copy wanted so far with its name, and each trait instance named with whether it is
/// declared.
#[derive(Clone, Default)]
pub(crate) struct Copied {
    fns: Layered<String, FnDecl>,
    handlers: Layered<String, HandlerDecl>,
    canons: Layered<String, CanonDecl>,
    seen: Layered<Want, ()>,
    fn_names: Layered<(String, Vec<Row>), String>,
    effects: Layered<String, (String, Row)>,
    declared: Layered<String, ()>,
    needs: Layered<String, Vec<Need>>,
    /// The capability parameters each copy was left without (`drop_idle`), by position in the
    /// list its rows give, the last first.
    idle: Layered<String, Vec<usize>>,
}

impl Copied {
    /// The tables frozen (`Layered::freeze`): what lowerings over std's share.
    pub(crate) fn freeze(self) -> Copied {
        Copied {
            fns: self.fns.freeze(),
            handlers: self.handlers.freeze(),
            canons: self.canons.freeze(),
            seen: self.seen.freeze(),
            fn_names: self.fn_names.freeze(),
            effects: self.effects.freeze(),
            declared: self.declared.freeze(),
            needs: self.needs.freeze(),
            idle: self.idle.freeze(),
        }
    }
}

/// `f` on each block an item of `prog` after `start` runs.
fn new_bodies(prog: &mut Program, start: &Prefix, f: &mut dyn FnMut(&mut Block)) {
    for d in &mut prog.fns[start.fns..] {
        f(&mut d.body);
    }
    for h in &mut prog.handlers[start.handlers..] {
        h.clauses.iter_mut().for_each(|c| f(&mut c.body));
        h.finally.iter_mut().for_each(&mut *f);
    }
    for s in &mut prog.structs[start.structs..] {
        s.drop.iter_mut().for_each(|d| f(&mut d.body));
    }
    for c in &mut prog.consts[start.consts..] {
        f(&mut c.body);
    }
}

/// Leaves out of each call of a function of `idle` the capabilities at its positions, in turn.
fn drop_args(c: ChildMut<'_>, idle: &dyn Fn(&str) -> Option<Vec<usize>>) {
    match c {
        ChildMut::Block(b) => ChildMut::Block(b).children(|c| drop_args(c, idle)),
        ChildMut::Expr(e) => {
            if let ExprKind::Call { callee, caps, .. } = &mut e.kind {
                for k in idle(callee).unwrap_or_default() {
                    caps.remove(k);
                }
            }
            ChildMut::Expr(e).children(|c| drop_args(c, idle));
        }
    }
}

/// A copy whose rows give one effect twice, its own `Alloc` and `F::E`'s, may name one of the
/// two alone, since an effect of a wider row it supplies is supplied once (`Rewrite::remap`).
/// The other, a stand-in's that its base uses and it does not, goes from its parameters and from
/// its calls, whose own copies may then be left with one as idle. `copies` are the new ones, each
/// with the function it copies.
fn drop_idle(
    prog: &mut Program,
    start: &Prefix,
    copies: &[(usize, String)],
    bases: &Layered<String, FnDecl>,
    gone: &mut Layered<String, Vec<usize>>,
) {
    if !gone.is_empty() {
        let before = |f: &str| gone.get(f).cloned();
        new_bodies(prog, start, &mut |b| drop_args(ChildMut::Block(b), &before));
    }
    // A stand-in's capability at `k` whose effect another gives. One the function writes stays:
    // what it supplies may be named by no code, as a `drops {Alloc}` bound's.
    let twice = |base: &str, caps: &[CapParam], k: usize| {
        let c = &caps[k];
        let own = |f: &FnDecl| f.caps.iter().any(|b| b.name == c.name);
        !bases.get(base).is_some_and(own)
            && (caps.iter().enumerate()).any(|(j, d)| {
                j != k
                    && d.effect == c.effect
                    && d.effect_args == c.effect_args
                    && d.region == c.region
            })
    };
    // Each copy that has one, with the positions its parameters had.
    let mut left: Vec<(usize, &str, Vec<usize>)> = (copies.iter())
        .map(|(i, base)| (*i, base.as_str()))
        .filter(|&(i, base)| {
            let d = &prog.fns[i];
            !prog.absent.fns.contains(&d.name) && (0..d.caps.len()).any(|k| twice(base, &d.caps, k))
        })
        .map(|(i, base)| (i, base, (0..prog.fns[i].caps.len()).collect()))
        .collect();
    let mut all: HashMap<String, Vec<usize>> = HashMap::new();
    loop {
        let mut round: HashMap<String, Vec<usize>> = HashMap::new();
        for (i, base, at) in &mut left {
            let d = &mut prog.fns[*i];
            let mut named = HashSet::new();
            crate::check::caps_named(&d.body, &mut named);
            let idle: Vec<bool> = (d.caps.iter())
                .map(|c| !named.contains(c.name.as_str()))
                .collect();
            for k in (0..idle.len()).rev() {
                if idle[k] && twice(base, &d.caps, k) {
                    d.caps.remove(k);
                    round.entry(d.name.clone()).or_default().push(k);
                    all.entry(d.name.clone()).or_default().push(at.remove(k));
                }
            }
        }
        if round.is_empty() {
            break;
        }
        let idle = |f: &str| round.get(f).cloned();
        new_bodies(prog, start, &mut |b| drop_args(ChildMut::Block(b), &idle));
    }
    for (name, mut at) in all {
        at.sort_unstable_by(|a, b| b.cmp(a));
        gone.insert(name, at);
    }
}

/// The program-wide state of `instantiate`.
struct Copier<'e> {
    env: &'e Env,
    queue: VecDeque<(Want, Span)>,
    seen: Layered<Want, ()>,
    effects: Layered<String, (String, Row)>,
    fn_names: Layered<(String, Vec<Row>), String>,
    /// Each function copy named this run, with the function it copies.
    named: Vec<(String, String)>,
    shown: Vec<(String, String)>,
    /// Each item's surface item span, in `ItemId` order, copies' included (`relocate`).
    origins: Vec<(ItemId, Span)>,
    /// Each relocated copy, the item it copies, and the note its diagnostics carry.
    copies: Vec<(ItemId, ItemId, String)>,
    /// Each capability a copy declares where its base declares a stand-in's, with the item its
    /// diagnostics are in and its effect, which messages name it by (`Records::cap`).
    caps: Vec<(ItemId, String, String)>,
    /// Each relocated copy whose W-Arity reads as a method call's, at its anchor
    /// (`method_calls`).
    methods: Vec<(ItemId, Span)>,
    /// The item being rewritten, by its copy's name, an impl by its handler's.
    item: String,
    /// The row each type parameter of an item rewritten this run is bounded at.
    bounded: HashMap<String, HashMap<String, Row>>,
    needs: Layered<String, Vec<Need>>,
    /// The uses, this run, of each function and impl generic in rows.
    users: HashMap<String, Vec<User>>,
}

impl Copier<'_> {
    /// Starts rewriting `item`, whose type parameters are bounded at `rows`.
    fn enter(&mut self, item: &str, rows: &HashMap<String, Row>) {
        self.item = item.to_string();
        self.bounded.insert(self.item.clone(), rows.clone());
    }

    /// Records that `by` uses `item`, and supplies what `item` needs so far.
    fn uses(&mut self, item: &str, user: User) {
        let all = self.users.entry(item.to_string()).or_default();
        if all.iter().any(|u| u.by == user.by && u.sub == user.sub) {
            return;
        }
        all.push(user.clone());
        for n in self.needs.get(item).cloned().unwrap_or_default() {
            self.supply(&n, &user);
        }
    }

    fn supply(&mut self, n: &Need, u: &User) {
        if let Some((_, ty)) = u.sub.iter().find(|(p, _)| *p == n.tparam) {
            self.impl_at(&u.by, &n.trait_, ty, &n.row, u.at);
        }
    }

    /// `item` needs `need`, unless its bound is that: so does each of its uses.
    fn need(&mut self, item: &str, need: Need) {
        let bounded = self.bounded.get(item).and_then(|r| r.get(&need.tparam));
        if bounded.is_none_or(|r| *r == need.row) {
            return;
        }
        let all = self.needs.or_default(item.to_string());
        if all.contains(&need) {
            return;
        }
        all.push(need.clone());
        for u in self.users.get(item).cloned().unwrap_or_default() {
            self.supply(&need, &u);
        }
    }

    /// Bounds the type parameters `tps` of `item` by what it needs of them too.
    fn bound_needs(&mut self, item: &str, tps: &mut [TypeParam]) {
        for n in self.needs.get(item).cloned().unwrap_or_default() {
            let Some(tp) = tps.iter_mut().find(|tp| tp.name == n.tparam) else {
                continue;
            };
            let declared = &self.bounded[item][&n.tparam];
            let own = inst_name(&n.trait_, declared);
            let Some(b) = tp.bound.canon.iter().find(|b| b.effect == own) else {
                continue;
            };
            let mut wider = b.clone();
            wider.effect = self.effect(&n.trait_, &n.row);
            tp.bound.canon.push(wider);
        }
    }

    fn want(&mut self, w: Want, at: Span) {
        if self.seen.add(w.clone()) {
            self.queue.push_back((w, at));
        }
    }

    /// Item-relative span `s` as a file-absolute one, its item's anchor added.
    fn file_span(&self, s: Span) -> Option<Span> {
        if s == Span::default() {
            return None;
        }
        if s.item == ItemId::FILE {
            return Some(s);
        }
        let i = (self.origins)
            .binary_search_by_key(&s.item, |&(i, _)| i)
            .ok()?;
        let lo = self.origins[i].1.lo + s.lo;
        Some(Span {
            file: s.file,
            item: ItemId::FILE,
            lo,
            hi: lo + (s.hi - s.lo),
        })
    }

    /// Anchors the copy `item` of item `old` at `at`, the site that instantiates it, so its
    /// diagnostics render there with `note` naming the copy (surface.md §10); `put_at` then
    /// moves its spans. `false`, and nothing recorded, for a copy wanted from nowhere.
    fn relocate(&mut self, item: ItemId, old: ItemId, at: Span, note: String) -> bool {
        let Some(abs) = self.file_span(at) else {
            return false;
        };
        self.origins.push((item, abs));
        self.copies.push((item, old, note));
        true
    }

    /// Records the copy `item` of `old`, relocated at `at` (`relocate`) but not yet moved
    /// there, as a method call `x.m(…)` when `old` holds one and no other call of `bodies` has
    /// a count of arguments its callee does not take: every span of the copy is its anchor, so
    /// its W-Arity, the base's again, reads as the method's there as in the base (decision
    /// 10070).
    fn method_calls(&mut self, item: ItemId, old: ItemId, at: Span, bodies: &[&Block]) {
        let env = self.env;
        let methods: Vec<Span> = env.records.method_calls(old).collect();
        if methods.is_empty() {
            return;
        }
        let mut other = false;
        for body in bodies {
            each_expr(Child::Block(body), &mut |e| {
                if let ExprKind::Call { callee, args, .. } = &e.kind
                    && (env.decls.fn_sig(callee)).is_some_and(|sig| sig.params.len() != args.len())
                    && !(self.file_span(e.span)).is_some_and(|s| methods.contains(&s))
                {
                    other = true;
                }
            });
        }
        if !other && let Some(abs) = self.file_span(at) {
            self.methods.push((item, abs));
        }
    }

    /// Records the capabilities of `caps` that `base` does not declare, in item `item`.
    fn name_caps(&mut self, item: ItemId, base: &[CapParam], caps: &[CapParam]) {
        let added = (caps.iter()).filter(|c| !base.iter().any(|b| b.name == c.name));
        for c in added {
            self.caps.push((item, c.name.clone(), c.effect.clone()));
        }
    }
}

/// Every span of `decl` but the prelude's at `at`, as item `item`'s whole extent.
fn put_at<T: SpansMut>(decl: &mut T, item: ItemId, at: Span) {
    let len = at.hi - at.lo;
    decl.spans_mut(&mut |s| {
        if *s != Span::default() && s.file != FileId::Prelude {
            *s = Span {
                file: at.file,
                item,
                lo: 0,
                hi: len,
            };
        }
    });
}

/// `f` on each expression of `c`, `c` first when it is one.
fn each_expr<'a>(c: Child<'a>, f: &mut dyn FnMut(&'a Expr)) {
    if let Child::Expr(e) = c {
        f(e);
    }
    c.children(|c| each_expr(c, f));
}

impl Copier<'_> {
    /// The instance of `trait_` at `row`, recorded for emission.
    fn effect(&mut self, trait_: &str, row: &Row) -> String {
        let name = inst_name(trait_, row);
        if !self.effects.contains_key(&name) {
            (self.effects).insert(name.clone(), (trait_.to_string(), row.clone()));
        }
        name
    }

    /// The name of `f`'s copy at the rows `tuple`: its own name at its own stand-ins, else one
    /// spelled from the rows alone, each row's effect count, then each effect by its length and
    /// name (`f__row_2_3Log_4Note`), so the copy is named whatever else the program copies
    /// (decision 11040) and two tuples never share a name.
    fn fn_name(&mut self, f: &str, tuple: &[Row]) -> String {
        let own: Vec<Row> = (self
            .env
            .rows
            .slots(f)
            .expect("a function generic in a row")
            .iter())
        .map(|s| vec![s.stand_in.clone()])
        .collect();
        if own == tuple {
            return f.to_string();
        }
        let key = (f.to_string(), tuple.to_vec());
        if let Some(n) = self.fn_names.get(&key) {
            return n.clone();
        }
        let mut n = format!("{f}__row");
        for row in tuple {
            let _ = write!(n, "_{}", row.len());
            for e in row {
                let _ = write!(n, "_{}{e}", e.len());
            }
        }
        self.fn_names.insert(key, n.clone());
        self.named.push((n.clone(), f.to_string()));
        n
    }

    /// Requires, in item `by`, `trait_`'s canonical impl for `ty` at `row`, a row holding `ty`'s
    /// own (`row_of` of the same impl): its handler's copy at `row`, and, since a copy gives every
    /// parameter its row, the impls of those parameters' types too, at `row`, which holds their
    /// rows. A type parameter's is `by`'s to be given (`need`).
    fn impl_at(&mut self, by: &str, trait_: &str, ty: &Ty, row: &Row, at: Span) {
        if let Ty::Param(p) = ty {
            let need = Need {
                tparam: p.clone(),
                trait_: trait_.to_string(),
                row: row.clone(),
            };
            return self.need(by, need);
        }
        let env = self.env;
        let Some((imp, sub)) = env.rows.serving(trait_, ty) else {
            return;
        };
        self.want(
            Want::Impl(trait_.to_string(), imp.handler.clone(), row.clone()),
            at,
        );
        for (q, tr) in &imp.params {
            if let Some((_, a)) = sub.iter().find(|(n, _)| n == q) {
                self.impl_at(by, tr, a, row, at);
                self.bounds_at(by, (&imp.tparams, q, tr), a, row, at);
            }
        }
        let user = User {
            by: by.to_string(),
            sub,
            at,
        };
        self.uses(&impl_name(imp, row), user);
    }

    /// `impl_at` for the traits that bound type parameter `p` of `tps` besides `first`, whose row
    /// `p`'s is: the copy bounds `p` by each at `row` (`rename_bounds`). One whose own row `row`
    /// does not hold has none there.
    fn bounds_at(
        &mut self,
        by: &str,
        (tps, p, first): (&[TypeParam], &str, &str),
        ty: &Ty,
        row: &Row,
        at: Span,
    ) {
        let env = self.env;
        let Some(tp) = tps.iter().find(|tp| tp.name == p) else {
            return;
        };
        let others = (tp.bound.canon.iter().map(|b| b.effect.as_str()))
            .filter(|&tr| tr != first && env.rows.has_row(tr));
        for tr in others {
            let held = match ty {
                Ty::Param(_) => true,
                _ => (env.rows.row_of(tr, ty, &HashMap::new()))
                    .is_none_or(|own| own.iter().all(|e| row.contains(e))),
            };
            if held {
                self.impl_at(by, tr, ty, row, at);
            }
        }
    }

    fn rename_bounds(&mut self, tparams: &mut [TypeParam], cur: &HashMap<String, Row>) {
        for tp in tparams {
            let Some(row) = cur.get(&tp.name) else {
                continue;
            };
            for b in &mut tp.bound.canon {
                if self.env.rows.has_row(&b.effect) {
                    b.effect = self.effect(&b.effect.clone(), row);
                }
            }
        }
    }

    fn block(&mut self, rw: &Rewrite<'_>, b: &mut crate::syntax::Block) {
        ChildMut::Block(b).children(|c| self.child(rw, c));
    }

    fn child(&mut self, rw: &Rewrite<'_>, c: ChildMut<'_>) {
        match c {
            ChildMut::Expr(e) => self.expr(rw, e),
            ChildMut::Block(b) => self.block(rw, b),
        }
    }

    fn expr(&mut self, rw: &Rewrite<'_>, e: &mut Expr) {
        let at = e.span;
        match &mut e.kind {
            ExprKind::WithCanon {
                effect,
                targs,
                caps,
                ..
            } if self.env.rows.has_row(effect.as_str()) => {
                let trait_ = effect.clone();
                if let Some((self_ty, _)) = targs.first() {
                    let r0 = self.env.rows.row_of(&trait_, self_ty, rw.cur0);
                    let r1 = self.env.rows.row_of(&trait_, self_ty, &rw.cur1);
                    if let (Some(r0), Some(r1)) = (r0, r1) {
                        let old = inst_trait_row(self.env, &trait_, &r0);
                        let new = inst_trait_row(self.env, &trait_, &r1);
                        *caps = rw.remap(&old, caps, &new);
                        *effect = self.effect(&trait_, &r1);
                        let self_ty = self_ty.clone();
                        self.impl_at(&self.item.clone(), &trait_, &self_ty, &r1, at);
                    }
                }
            }
            ExprKind::Call {
                callee,
                targs,
                caps,
                ..
            } if self.env.rows.slots(callee.as_str()).is_some() => {
                let f = callee.clone();
                self.call(rw, &f, targs, caps, callee, at);
            }
            _ => {}
        }
        ChildMut::Expr(e).children(|c| self.child(rw, c));
    }

    /// A call of `f`, generic in rows: the copy at its arguments' rows, its capabilities
    /// supplied per row.
    fn call(
        &mut self,
        rw: &Rewrite<'_>,
        f: &str,
        targs: &[(Ty, Span)],
        caps: &mut Vec<CapArg>,
        callee: &mut String,
        at: Span,
    ) {
        let Some(sig) = self.env.decls.fn_sig(f) else {
            return;
        };
        let slots = (self.env.rows.slots(f).expect("a function generic in a row")).to_vec();
        let names: Vec<&str> = TypeParam::types(&sig.tparams)
            .map(|tp| tp.name.as_str())
            .collect();
        let mut t0 = Vec::new();
        let mut t1 = Vec::new();
        let mut args = Vec::new();
        for s in &slots {
            let Some(i) = names.iter().position(|n| *n == s.tparam) else {
                return;
            };
            let Some((ty, _)) = targs.get(i) else { return };
            let (Some(r0), Some(r1)) = (
                self.env.rows.row_of(&s.trait_, ty, rw.cur0),
                self.env.rows.row_of(&s.trait_, ty, &rw.cur1),
            ) else {
                return;
            };
            t0.push(r0);
            t1.push(r1);
            args.push(ty.clone());
        }
        let mut out = Vec::new();
        let mut rest = caps.iter();
        for cp in &sig.caps {
            match slots.iter().position(|s| s.stand_in == cp.effect) {
                Some(j) => {
                    let taken: Vec<CapArg> = rest.by_ref().take(t0[j].len()).cloned().collect();
                    out.extend(rw.remap(&t0[j], &taken, &t1[j]));
                }
                None => out.extend(rest.next().cloned()),
            }
        }
        *caps = out;
        *callee = self.fn_name(f, &t1);
        if *callee != f {
            self.want(Want::Fn(f.to_string(), t1.clone()), at);
        }
        let by = self.item.clone();
        for ((s, ty), row) in slots.iter().zip(&args).zip(&t1) {
            self.impl_at(&by, &s.trait_, ty, row, at);
            self.bounds_at(&by, (&sig.tparams, &s.tparam, &s.trait_), ty, row, at);
        }
        let sub = (slots.iter().map(|s| s.tparam.clone())).zip(args).collect();
        self.uses(&callee.clone(), User { by, sub, at });
    }
}

/// `decl`'s capability parameters with each stand-in's replaced per `sigma`: one per effect of
/// its row, named after it (`by_slot`, a function's), or, in a handler, one per effect no
/// written one gives, shared. What each stand-in capability became, per effect.
fn expand_caps(
    env: &Env,
    caps: &mut Vec<CapParam>,
    sigma: &HashMap<String, Row>,
    by_slot: bool,
) -> HashMap<String, Vec<(String, String)>> {
    let mut map: HashMap<String, Vec<(String, String)>> = HashMap::new();
    let mut out: Vec<CapParam> = Vec::new();
    let mut added: Vec<CapParam> = Vec::new();
    let fixed: Vec<CapParam> = (caps.iter())
        .filter(|c| !sigma.contains_key(&c.effect))
        .cloned()
        .collect();
    for c in caps.iter() {
        let Some(row) = sigma.get(&c.effect) else {
            out.push(c.clone());
            continue;
        };
        let mut got = Vec::new();
        for e in row {
            let name = if by_slot {
                let n = format!("{}__{}", c.name, e.replace("__", "_"));
                let mut cap = row_cap(env, n.clone(), e, c.span, true);
                // What the stand-in's bound says (`F::E portable`) binds each capability of its row.
                for a in &c.bound.attrs {
                    if !cap.bound.attrs.contains(a) {
                        cap.bound.attrs.push(*a);
                    }
                }
                for o in &c.bound.opt_in {
                    if !cap.bound.opt_in.contains(o) {
                        cap.bound.opt_in.push(*o);
                    }
                }
                out.push(cap);
                n
            } else if let Some(f) = fixed
                .iter()
                .find(|f| f.effect == *e && f.effect_args.is_empty())
            {
                f.name.clone()
            } else if let Some(a) = added.iter().find(|a| a.effect == *e) {
                a.name.clone()
            } else {
                let n = format!("__row_{}", e.replace("__", "_"));
                added.push(row_cap(env, n.clone(), e, c.span, false));
                n
            };
            got.push((e.clone(), name));
        }
        map.insert(c.name.clone(), got);
    }
    out.extend(added);
    *caps = out;
    map
}

/// `cur0` with each stand-in replaced per `sigma`.
fn subst_rows(cur0: &HashMap<String, Row>, sigma: &HashMap<String, Row>) -> HashMap<String, Row> {
    (cur0.iter())
        .map(|(p, r)| {
            let row = (r.iter())
                .flat_map(|e| sigma.get(e).cloned().unwrap_or_else(|| vec![e.clone()]))
                .collect();
            (p.clone(), norm(row))
        })
        .collect()
}

/// A fresh item with no nodes: the anchor of a relocated copy's spans or of an instance
/// effect's. A copy's nodes keep their base's ids: it is its base's body with only names and
/// capability lists rewritten, so every per-node table gets the same entries from either.
fn fresh_item(prog: &mut Program) -> ItemId {
    let item = ItemId(prog.items.len() as u32);
    prog.items.push(Default::default());
    item
}

/// Instantiates the associated rows of the items a set of files added to the program (those
/// after `start`): every trait effect a body, bound, handler or `canon` names is renamed to its
/// row's instance, every row-generic function and impl is copied at each row the program
/// reaches (functions' stand-in forms stay, checked once), and the instances' effects are
/// declared. `origins` gains each copy's anchor: the site that instantiates it
/// (`Copier::relocate`); `copied`, what an earlier set's instantiation left, gains this one's.
pub(crate) fn instantiate(
    env: &mut Env,
    prog: &mut Program,
    origins: &mut Vec<(ItemId, Span)>,
    copied: &mut Copied,
    start: Prefix,
) {
    env.rows.emit_stand_ins(prog);
    if !env.rows.any() {
        return;
    }
    // The handlers and `canon`s of impls with rows, copied per row below.
    let impl_handlers: HashSet<String> =
        (env.rows.impls()).map(|(_, i)| i.handler.clone()).collect();
    let mut added = prog.handlers.split_off(start.handlers);
    added.retain(|h| {
        if impl_handlers.contains(&h.name) {
            copied.handlers.insert(h.name.clone(), h.clone());
            return false;
        }
        true
    });
    prog.handlers.extend(added);
    let mut added = prog.canons.split_off(start.canons);
    added.retain(|c| {
        if impl_handlers.contains(&c.handler) {
            copied.canons.insert(c.handler.clone(), c.clone());
            return false;
        }
        true
    });
    prog.canons.extend(added);
    for f in &prog.fns[start.fns..] {
        if env.rows.slots(&f.name).is_some() {
            copied.fns.insert(f.name.clone(), f.clone());
        }
    }
    let (handlers_at, structs_at, consts_at) = (start.handlers, start.structs, start.consts);
    let (base_fns, bases, base_canons) = (&copied.fns, &copied.handlers, &copied.canons);

    let env_ref: &Env = env;
    let mut cp = Copier {
        env: env_ref,
        queue: VecDeque::new(),
        seen: std::mem::take(&mut copied.seen),
        effects: std::mem::take(&mut copied.effects),
        fn_names: std::mem::take(&mut copied.fn_names),
        named: Vec::new(),
        shown: Vec::new(),
        origins: std::mem::take(origins),
        copies: Vec::new(),
        caps: Vec::new(),
        methods: Vec::new(),
        item: String::new(),
        bounded: HashMap::new(),
        needs: std::mem::take(&mut copied.needs),
        users: HashMap::new(),
    };
    let empty = HashMap::new();
    let mut copies = Vec::new();
    // Every item as lowered: renamed at its own rows.
    for f in &mut prog.fns[start.fns..] {
        let cur0 = env_ref.rows.context(&f.name).map_or(&empty, |c| &c.rows);
        let rw = Rewrite {
            cur0,
            cur1: cur0.clone(),
            sigma: HashMap::new(),
            caps: HashMap::new(),
        };
        cp.rename_bounds(&mut f.tparams, cur0);
        cp.enter(&f.name, cur0);
        cp.block(&rw, &mut f.body);
    }
    let plain = Rewrite {
        cur0: &empty,
        cur1: HashMap::new(),
        sigma: HashMap::new(),
        caps: HashMap::new(),
    };
    cp.enter("", &empty);
    for h in &mut prog.handlers[handlers_at..] {
        for c in &mut h.clauses {
            cp.block(&plain, &mut c.body);
        }
        if let Some(fin) = &mut h.finally {
            cp.block(&plain, fin);
        }
    }
    for s in &mut prog.structs[structs_at..] {
        if let Some(d) = &mut s.drop {
            cp.block(&plain, &mut d.body);
        }
    }
    for c in &mut prog.consts[consts_at..] {
        cp.block(&plain, &mut c.body);
    }
    // Each impl at its own row: the stand-in check of one generic in rows, the instance of
    // one that is not; a closure's only where the program reaches it. An earlier set's are
    // wanted already.
    for imp in env_ref.rows.impls() {
        if imp.1.closure {
            continue;
        }
        let row = own_row(imp.1);
        cp.want(
            Want::Impl(imp.0.clone(), imp.1.handler.clone(), row),
            Span::default(),
        );
    }

    while let Some((w, at)) = cp.queue.pop_front() {
        match w {
            Want::Fn(f, tuple) => {
                let Some(base) = base_fns.get(&f) else {
                    continue;
                };
                let slots = env_ref.rows.slots(&f).expect("a function generic in a row");
                let cur0 = &env_ref.rows.context(&f).expect("its row context").rows;
                let sigma: HashMap<String, Row> = (slots.iter().zip(&tuple))
                    .map(|(s, r)| (s.stand_in.clone(), r.clone()))
                    .collect();
                let mut d = base.clone();
                let caps = expand_caps(env_ref, &mut d.caps, &sigma, true);
                let rw = Rewrite {
                    cur0,
                    cur1: subst_rows(cur0, &sigma),
                    sigma,
                    caps,
                };
                d.name = cp.fn_name(&f, &tuple);
                d.public = false;
                d.test = false;
                d.export = None;
                // A copy is its base's code, whose mark the base keeps (R-Comptime clause 8).
                if d.name != f {
                    d.evaluable = crate::syntax::Evaluable::Implied;
                    prog.packages
                        .copied(d.name.clone(), f.clone(), base.span.file);
                }
                let item = fresh_item(prog);
                let rows: Vec<String> = (slots.iter().zip(&tuple))
                    .map(|(s, r)| {
                        let head = if s.tparam == "Self_" {
                            "Self"
                        } else {
                            &s.tparam
                        };
                        let e = env_ref.rows.row_name(&s.trait_);
                        format!("`{head}::{e}` = {{{}}}", r.join(", "))
                    })
                    .collect();
                let note = format!("in `{f}` at {}", rows.join(", "));
                if cp.relocate(item, base.body.id.item, at, note) {
                    cp.method_calls(item, base.body.id.item, at, &[&d.body]);
                    put_at(&mut d, item, at);
                    prog.packages.copied_item(item, base.span.file);
                }
                // After the move: a copy it wants is wanted from here.
                cp.rename_bounds(&mut d.tparams, &rw.cur1);
                cp.enter(&d.name, &rw.cur1);
                cp.block(&rw, &mut d.body);
                cp.name_caps(d.span.item, &base.caps, &d.caps);
                copies.push((prog.fns.len(), f));
                prog.fns.push(d);
            }
            Want::Impl(trait_, handler, row) => {
                let Some(imp) = (env_ref.rows.impls_of(&trait_))
                    .and_then(|is| is.iter().find(|i| i.handler == handler))
                else {
                    continue;
                };
                let (Some(base), Some(canon)) = (bases.get(&handler), base_canons.get(&handler))
                else {
                    continue;
                };
                let own = own_row(imp);
                // Every row an impl is wanted at holds its own (`impl_at`), so its fixed effects.
                debug_assert!(
                    imp.fixed.iter().all(|e| row.contains(e)),
                    "`{handler}` wanted at {row:?}, without its fixed {:?}",
                    imp.fixed
                );
                let mut sigma: HashMap<String, Row> = HashMap::new();
                for c in &base.caps {
                    if env_ref.rows.is_stand_in(&c.effect) {
                        sigma.insert(c.effect.clone(), row.clone());
                    }
                }
                let mut h = base.clone();
                let caps = expand_caps(env_ref, &mut h.caps, &sigma, false);
                let cur1: HashMap<String, Row> = imp
                    .params
                    .iter()
                    .map(|(p, _)| (p.clone(), row.clone()))
                    .collect();
                let rw = Rewrite {
                    cur0: &imp.env0,
                    cur1,
                    sigma,
                    caps,
                };
                let name = impl_name(imp, &row);
                cp.enter(&name, &rw.cur1);
                h.name = name.clone();
                if name != handler {
                    cp.shown.push((name.clone(), handler.clone()));
                    prog.packages
                        .copied(name.clone(), handler.clone(), base.span.file);
                }
                h.effect = cp.effect(&trait_, &row);
                let mut c = canon.clone();
                c.effect = h.effect.clone();
                c.handler = name;
                // A closure's impl is the user's own code: it stays at the literal.
                if row != own
                    && !imp.closure
                    && let Some(old) = h.clauses.first().map(|c| c.body.id.item)
                {
                    let item = fresh_item(prog);
                    let e = env_ref.rows.row_name(&trait_);
                    let note = format!("in `{handler}` at `Self::{e}` = {{{}}}", row.join(", "));
                    if cp.relocate(item, old, at, note) {
                        let bodies: Vec<&Block> = (h.clauses.iter().map(|c| &c.body))
                            .chain(&h.finally)
                            .collect();
                        cp.method_calls(item, old, at, &bodies);
                        put_at(&mut h, item, at);
                        put_at(&mut c, item, at);
                        prog.packages.copied_item(item, base.span.file);
                    }
                }
                let ops = inst_ops(env_ref, &trait_, &row);
                for cl in &mut h.clauses {
                    if let Some(o) = ops.iter().find(|o| o.name == cl.op) {
                        cl.kind = o.kind;
                    }
                    cp.block(&rw, &mut cl.body);
                }
                if let Some(fin) = &mut h.finally {
                    cp.block(&rw, fin);
                }
                cp.rename_bounds(&mut h.tparams, &rw.cur1);
                cp.rename_bounds(&mut c.tparams, &rw.cur1);
                cp.name_caps(h.span.item, &base.caps, &h.caps);
                prog.handlers.push(h);
                prog.canons.push(c);
            }
        }
    }
    for f in &mut prog.fns[start.fns..] {
        cp.bound_needs(&f.name, &mut f.tparams);
    }
    for h in &mut prog.handlers[handlers_at..] {
        cp.bound_needs(&h.name, &mut h.tparams);
    }
    for c in &mut prog.canons[start.canons..] {
        cp.bound_needs(&c.handler, &mut c.tparams);
    }
    // The instances this run named, in name order, which numbers their items.
    let mut effects: Vec<(String, (String, Row))> = (cp.effects.iter())
        .filter(|(n, _)| !copied.declared.contains_key(*n))
        .map(|(n, e)| (n.clone(), e.clone()))
        .collect();
    effects.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    let mut shown: Vec<(String, String)> = std::mem::take(&mut cp.shown);
    shown.extend(cp.named.iter().cloned());
    // A copy of a function elaborated without its body has none either.
    let absent: Vec<String> = (cp.named.iter())
        .filter(|(_, f)| prog.absent.fns.contains(f))
        .map(|(n, _)| n.clone())
        .collect();
    prog.absent.fns.extend(absent);
    drop_idle(prog, &start, &copies, &copied.fns, &mut copied.idle);
    copied.seen = std::mem::take(&mut cp.seen);
    copied.needs = std::mem::take(&mut cp.needs);
    copied.effects = std::mem::take(&mut cp.effects);
    copied.fn_names = std::mem::take(&mut cp.fn_names);
    *origins = std::mem::take(&mut cp.origins);
    let caps = std::mem::take(&mut cp.caps);
    let methods = std::mem::take(&mut cp.methods);
    // A relocated copy names its generated capabilities as the item it copies does, and the
    // capabilities a copy declares for a stand-in's by their effects.
    for (item, old, note) in std::mem::take(&mut cp.copies) {
        env.records.copy(item, old, note);
    }
    for (item, cap, effect) in caps {
        env.records.cap(item, cap, effect);
    }
    for (item, call) in methods {
        env.records.method_call(item, call);
    }
    for (name, (trait_, row)) in effects {
        copied.declared.insert(name.clone(), ());
        if row.is_empty() {
            continue;
        }
        let Some(base) = env.decls.effect(&trait_) else {
            continue;
        };
        let mut d = (**base).clone();
        d.name = name.clone();
        d.ops = inst_ops(env, &trait_, &row);
        // Its own item, anchored where the trait is declared: its `canon` bound's nodes are
        // numbered in it (`derive_canon_bounds`), as a shared one would merge their divergence
        // with another unit's (R-Residual), and its spans, file-absolute in the trait's
        // environment declaration (`lower_program` enters it unrebased), are counted from that
        // anchor as a lowered item's are (`Decls::rebased`): an edit elsewhere moves none (the
        // memo compares declarations).
        let item = fresh_item(prog);
        let at = d.span;
        debug_assert!(
            at != Span::default() && at.item == ItemId::FILE,
            "trait {trait_} unanchored: {at:?}"
        );
        d.spans_mut(&mut |s| {
            if *s == Span::default() {
                return;
            }
            debug_assert!(
                s.item == ItemId::FILE && s.file == at.file && at.lo <= s.lo && s.hi <= at.hi,
                "a span of effect {name} outside its trait's {at:?}: {s:?}"
            );
            *s = Span {
                file: s.file,
                item,
                lo: s.lo - at.lo,
                hi: s.hi - at.lo,
            };
        });
        origins.push((item, at));
        prog.effects.push(d);
        shown.push((name, trait_));
    }
    env.records.shown_as(shown);
}

/// The name of `imp`'s handler's copy at `row`: its own at its own row.
fn impl_name(imp: &RowImpl, row: &Row) -> String {
    match *row == own_row(imp) {
        true => imp.handler.clone(),
        false => format!("{}__row_{}", imp.handler, mangle(row)),
    }
}

/// The row an impl is lowered at: its written effects, and its stand-in when it has rows of
/// parameters (its check once).
fn own_row(imp: &RowImpl) -> Row {
    let mut r = imp.fixed.clone();
    if !imp.params.is_empty() {
        r.push(imp.own.clone());
    }
    norm(r)
}
