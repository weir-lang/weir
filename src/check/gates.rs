//! By which mutex code reaches storage (R-Spawn clause 21): what an `&mut` in a mutex's payload
//! leads to is written under its lock, so two codes that reach it through that mutex alone do not
//! race there. Every compare of what runs beside other code asks `Checker::races`.

use super::loanstate::{Loan, Route};
use super::*;

/// How a walk came to a node. Where nothing says, `Open`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Gate {
    /// By no `&mut`, as a mutex is that several tasks lock.
    Seen,
    /// Through the payload of the mutexes this node holds, the innermost on the way.
    Under(usize),
    Open,
}

/// Each node a walk came to, by every way it did.
pub(super) type Gates = BTreeMap<usize, BTreeSet<Gate>>;

/// Code beside other code: the nodes it writes or uses, and what its walk starts from, where the
/// storage it reaches is all it reaches it by.
pub(super) type Side<'a> = (&'a BTreeSet<usize>, Option<&'a BTreeSet<usize>>);

/// The one mutex that `holders`, the storage a lock is of, name: not the stand-ins of the values
/// it was made of.
pub(super) fn one_mutex(ctx: &Ctx, holders: &BTreeSet<usize>) -> Option<usize> {
    let mut named = (holders.iter().copied()).filter(|&h| ctx.locals[h].kind != LocalKind::Holder);
    let one = named.next()?;
    named.next().is_none().then_some(one)
}

impl<'p> Checker<'p> {
    /// Whether every borrow a value of type `t` holds, and every value this code cannot see, lies
    /// in a mutex: who reaches it reads none of what they lead to without the lock.
    pub(super) fn locks_all(&self, t: &Ty) -> bool {
        let mut seen: FxSet<Ty> = FxSet::default();
        let (mut work, mut any) = (vec![t.clone()], false);
        while let Some(t) = work.pop() {
            match &t {
                Ty::Mutex(_) => any = true,
                Ty::Boxed(_, i) | Ty::Array(_, i) | Ty::Slice(i) => work.push((**i).clone()),
                Ty::Named(n, _, args) if self.carries_borrow(&t) => {
                    if seen.insert(self.idx.once(&t)) {
                        work.extend(self.idx.fields_at(n, args).unwrap_or_default());
                    }
                }
                t if self.carries_borrow(t) => return false,
                _ => {}
            }
        }
        any
    }

    /// What a report of a race or of a borrow let out adds where one of `held` reaches a mutex
    /// over an `&mut`, which is not shared as it is: what works instead.
    pub(super) fn owns_instead<'t>(&self, held: impl IntoIterator<Item = &'t Ty>) -> &'static str {
        let mut seen: FxSet<(Ty, bool)> = FxSet::default();
        let mut work: Vec<(Ty, bool)> = held.into_iter().map(|t| (t.clone(), false)).collect();
        while let Some((t, locked)) = work.pop() {
            match &t {
                Ty::Borrow(Mutability::Mut, ..) if locked => {
                    return "; let the mutex own the value (`mutex(v)`), which any number of tasks may lock, and take it back with `replace` in a last `with_lock`";
                }
                Ty::Mutex(i) => work.push(((**i).clone(), true)),
                Ty::Borrow(_, i, _) | Ty::Boxed(_, i) | Ty::Array(_, i) | Ty::Rc(_, _, i) => {
                    work.push(((**i).clone(), locked));
                }
                Ty::Named(n, _, args) if self.carries_borrow(&t) => {
                    if seen.insert((self.idx.once(&t), locked)) {
                        let fields = self.idx.fields_at(n, args).unwrap_or_default();
                        work.extend(fields.into_iter().map(|f| (f, locked)));
                    }
                }
                _ => {}
            }
        }
        ""
    }

    /// Whether a capture of type `t` lends its `&mut`s only under a lock.
    pub(super) fn lends_locked(&self, t: &Ty) -> bool {
        let mut t = t;
        while let Ty::Borrow(Mutability::Shared, i, _) = t {
            t = i;
        }
        self.locks_all(t)
    }

    /// How code that has `from` reaches each node it does (`Ctx::reach_atoms`).
    pub(super) fn gates(&self, ctx: &Ctx, flow: &Flow, from: &BTreeSet<usize>) -> Gates {
        let mut out = Gates::new();
        let mut work: Vec<(usize, Gate)> = from.iter().map(|&x| (x, Gate::Seen)).collect();
        // What a borrow of a mutex names beside it, which lies behind the mutex, or by no way seen.
        let mut beside = Vec::new();
        let is_lock = |x: usize| ctx.stood_ty(x).is_some_and(|t| self.locks_all(t));
        loop {
            let Some((x, by)) = work.pop() else {
                let left = |x: &usize| !out.contains_key(x);
                let left = std::mem::take(&mut beside).into_iter().filter(left);
                work.extend(left.map(|x| (x, Gate::Open)));
                if work.is_empty() {
                    return out;
                }
                continue;
            };
            // What a lock running here lends its body is reached under it.
            let lent = ctx.locks.iter().rev().find(|r| r.lent.contains(&x));
            let by = lent.map_or(by, |r| match one_mutex(ctx, &r.holder) {
                Some(h) => Gate::Under(h),
                None => Gate::Open,
            });
            if !out.entry(x).or_default().insert(by) || ctx.is_element(x) {
                continue;
            }
            let excl = |l: &Loan| l.excl;
            let next = match (by, ctx.stood_ty(x)) {
                // The value a mutex was made of is that mutex.
                (Gate::Under(h), _) if ctx.locals[x].kind == LocalKind::Holder => Gate::Under(h),
                (_, Some(t)) if self.locks_all(t) => Gate::Under(x),
                (Gate::Under(h), _) => Gate::Under(h),
                _ if ctx.nodes.loans.get(&x).is_some_and(excl) => Gate::Open,
                (Gate::Seen, _) if ctx.loan_marker(x) => Gate::Seen,
                (Gate::Seen, Some(t)) if !self.has_mut_borrow(t) => Gate::Seen,
                (Gate::Seen, Some(t)) if self.lends_locked(t) => {
                    let of = flow.origins(x).iter().copied().filter(|&o| o != x);
                    let (locks, rest) = of.partition::<Vec<usize>, _>(|&o| is_lock(o));
                    work.extend(locks.into_iter().map(|o| (o, Gate::Seen)));
                    beside.extend(rest);
                    continue;
                }
                _ => Gate::Open,
            };
            work.extend((flow.origins(x).iter().filter(|&&o| o != x)).map(|&o| (o, next)));
        }
    }

    /// Whether two codes that reach node `x` so are apart there: both under one lock, or it is
    /// the mutex, which both lock.
    pub(super) fn one_lock(&self, ctx: &Ctx, x: usize, (a, b): (&Gates, &Gates)) -> bool {
        let one = |g: &Gates| {
            let by = g.get(&x)?;
            (by.len() == 1).then(|| by.first().copied()).flatten()
        };
        match (one(a), one(b)) {
            (Some(Gate::Under(h)), Some(Gate::Under(k))) => h == k,
            (Some(Gate::Seen), Some(Gate::Seen)) => {
                ctx.stood_ty(x).is_some_and(|t| self.locks_all(t))
            }
            _ => false,
        }
    }

    /// Whether two codes meet nowhere, by the ways each reaches what it does (R-Loan clause 30):
    /// what both reach, each reaches by known ways alone, which part.
    pub(super) fn ways_part(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (a, a_by): (&BTreeSet<usize>, &BTreeSet<usize>),
        (b, b_by): (&BTreeSet<usize>, &BTreeSet<usize>),
    ) -> bool {
        let none = BTreeSet::new();
        let (a_rest, a_ways) = self.ways_to(ctx, flow, (a_by, &none), a);
        let (b_rest, b_ways) = self.ways_to(ctx, flow, (b_by, &none), b);
        let storage = |mut s: BTreeSet<usize>| {
            s.retain(|&x| !ctx.loan_marker(x));
            s
        };
        let part = |(_, r): &(_, Route)| b_ways.iter().all(|(_, o)| r.parts(o));
        !a_ways.is_empty()
            && !b_ways.is_empty()
            && a_ways.iter().all(part)
            && !self.atoms_meet(ctx, flow, &storage(a_rest), b)
            && !self.atoms_meet(ctx, flow, a, &storage(b_rest))
    }

    /// Whether what `written` writes meets what `used` uses, as two codes that run beside each
    /// other do (`atoms_meet`), but where one lock keeps them apart.
    pub(super) fn races(&self, ctx: &Ctx, flow: &Flow, written: Side<'_>, used: Side<'_>) -> bool {
        if written.0.is_empty() || !self.atoms_meet(ctx, flow, written.0, used.0) {
            return false;
        }
        let (Some(a), Some(b)) = (written.1, used.1) else {
            return true;
        };
        if self.ways_part(ctx, flow, (written.0, a), (used.0, b)) {
            return false;
        }
        let gates = (self.gates(ctx, flow, a), self.gates(ctx, flow, b));
        let left = |s: &BTreeSet<usize>| -> BTreeSet<usize> {
            (s.iter().copied())
                .filter(|&x| !ctx.loan_marker(x) && !self.one_lock(ctx, x, (&gates.0, &gates.1)))
                .collect()
        };
        self.atoms_meet(ctx, flow, &left(written.0), &left(used.0))
    }
}
