//! What two operands of one use share (R-Loan clause 17): each reaches what the loans it holds
//! lend, a closure those of its captures, each of the place its code names.

use super::loanstate::{LoanPlace, Route, Spot};
use super::*;
use crate::syntax::MatchMode;

/// What an operand reaches, where every way there is known.
#[derive(Default)]
pub(super) struct Lent {
    places: Vec<Place>,
    /// The storage it reaches behind those places, or by an instance it enters.
    rest: BTreeSet<usize>,
    /// Whether it may write `rest`.
    writes_rest: bool,
}

struct Place {
    spots: Vec<Spot>,
    route: Option<Route>,
    written: bool,
}

/// How a closure's body uses a place.
#[derive(Clone, Copy, PartialEq)]
enum Use {
    /// Written, or lent to a writer.
    Write,
    /// Lent to a reader.
    Lend,
    /// Read out, or moved.
    Value,
}

impl Lent {
    /// Whether what this one writes meets what `o` reaches.
    pub(super) fn meets(&self, by: &Checker, (ctx, flow): (&Ctx, &Flow), o: &Lent) -> bool {
        let lies = |p: &Place, rest: &BTreeSet<usize>| {
            (p.spots.iter()).any(|s| by.atoms_meet(ctx, flow, &s.base, rest))
        };
        let written = || self.places.iter().filter(|p| p.written);
        let storage = |of: &BTreeSet<usize>| -> BTreeSet<usize> {
            (of.iter().copied())
                .filter(|&x| !ctx.loan_marker(x))
                .collect()
        };
        written().any(|p| lies(p, &o.rest) || o.places.iter().any(|q| p.meets(by, (ctx, flow), q)))
            || self.writes_rest
                && (by.atoms_meet(ctx, flow, &storage(&self.rest), &storage(&o.rest))
                    || o.places.iter().any(|q| lies(q, &self.rest)))
    }
}

impl Place {
    fn meets(&self, by: &Checker, (ctx, flow): (&Ctx, &Flow), o: &Place) -> bool {
        if let (Some(a), Some(b)) = (&self.route, &o.route)
            && a.parts(b)
        {
            return false;
        }
        (self.spots.iter()).any(|s| {
            (o.spots.iter())
                .any(|t| by.spots_meet(ctx, flow, (&s.base, &s.path), (&t.base, &t.path)))
        })
    }
}

/// The place itself and each it may be instead.
fn all_of(lp: &LoanPlace) -> Vec<Spot> {
    let own = Spot {
        base: lp.base.clone(),
        path: lp.path.clone(),
    };
    (std::iter::once(own))
        .chain(lp.spots().map(|(_, s)| s))
        .collect()
}

impl Checker<'_> {
    /// What an operand of type `ty` holding `origins` reaches, closure `c` if it is one; `None`
    /// where some way there is not known, and it counts for all that its origins lead to.
    pub(super) fn lent(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (c, ty, origins): (Option<&ClosureSig>, &Ty, &BTreeSet<usize>),
    ) -> Option<Lent> {
        // A clause's own state and frame are no loan's.
        if ctx.clause.is_some() || ctx.self_state.is_some() {
            return None;
        }
        // Where a write ended a loan the pointer leads there still, though no loan says so.
        if (flow.reach(origins).iter()).any(|&x| ctx.ended_loan(x).is_some()) {
            return None;
        }
        let mut out = Lent::default();
        match (c, ty) {
            (Some(c), _) => self.captures(ctx, flow, c, origins, &mut out)?,
            (None, Ty::Borrow(m, to, _)) => {
                let lp = ctx.handed_place(flow, ty, origins)?;
                self.leads(ctx, flow, (lp, None), to, *m == Mutability::Mut, &mut out)?;
                out.writes_rest = *m == Mutability::Mut;
            }
            (None, Ty::Fn(..)) => return None,
            _ => self.holds(ctx, flow, ty, origins, &mut out)?,
        }
        Some(out)
    }

    /// Adds what a value of type `ty`, no borrow itself, reaches: the place of each loan it holds.
    fn holds(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        ty: &Ty,
        origins: &BTreeSet<usize>,
        out: &mut Lent,
    ) -> Option<()> {
        let shared = Ty::Borrow(Mutability::Shared, Box::new(ty.clone()), None);
        if self.has_mut_borrow(&shared) || self.idx.may_carry(ty) {
            return None;
        }
        let own = ctx.own_loans(flow, origins);
        let mut bases = BTreeSet::new();
        for l in &own {
            let loan = &ctx.nodes.loans[l];
            if loan.holder || loan.base.is_empty() {
                return None;
            }
            let lp = LoanPlace {
                base: loan.base.clone(),
                behind: loan.behind.clone(),
                path: loan.path.clone(),
                may: loan.may.clone(),
                ..LoanPlace::default()
            };
            let spots = all_of(&lp);
            let base = spots.iter().flat_map(|s| s.base.iter().copied()).collect();
            out.rest.extend(loan.behind.iter().copied());
            out.rest.extend(ctx.contents(flow, &base));
            out.writes_rest |= loan.excl;
            bases.extend(base);
            bases.extend(loan.base.iter().copied());
            out.places.push(Place {
                spots,
                route: flow.routes.get(l).cloned(),
                written: loan.excl,
            });
        }
        // Where some of what it holds is no loan's, it may lead anywhere there.
        let told = |&x: &usize| ctx.loan_marker(x) || bases.contains(&x);
        origins.iter().all(told).then_some(())
    }

    /// Adds place `lp` of type `ty`, written by `route` if one is said, and what lies behind it.
    fn leads(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (lp, route): (LoanPlace, Option<Route>),
        ty: &Ty,
        written: bool,
        out: &mut Lent,
    ) -> Option<()> {
        let shared = Ty::Borrow(Mutability::Shared, Box::new(ty.clone()), None);
        // What a lock or an owner there lets it write is said by no place.
        if self.has_mut_borrow(&shared) || self.idx.may_carry(ty) {
            return None;
        }
        let spots = all_of(&lp);
        if spots.iter().all(|s| s.base.is_empty()) && !lp.of_static() {
            return None;
        }
        out.rest.extend(lp.behind.iter().copied());
        if self.carries_borrow(ty) {
            let base = spots.iter().flat_map(|s| s.base.iter().copied()).collect();
            out.rest.extend(ctx.contents(flow, &base));
        }
        out.places.push(Place {
            spots,
            route: route.or(lp.route),
            written,
        });
        Some(())
    }

    /// Adds what closure `c`, which holds `origins`, reaches: each place that its body names of
    /// a local it captures, and what the instances it enters do.
    fn captures(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        c: &ClosureSig,
        origins: &BTreeSet<usize>,
        out: &mut Lent,
    ) -> Option<()> {
        let unseen = |w: &CapWrite| !matches!(w, CapWrite::Local(_) | CapWrite::Allocator(_));
        if !c.opaque.is_empty()
            || !c.self_fields.is_empty()
            || !c.moved.is_empty()
            || !c.held.is_empty()
            || c.writes.iter().any(unseen)
        {
            return None;
        }
        // Each captured name still denotes what it did at the literal.
        let site = &c.site;
        let mut named: BTreeMap<&str, (usize, bool)> = BTreeMap::new();
        for i in ClosureSite::resolved(&site.names) {
            if let (n, Binding::Local(x)) = &site.names[i]
                && c.captured.iter().any(|(m, _)| m == n)
            {
                match ctx.lookup(n) {
                    Some(Binding::Local(y)) if x == y => named.insert(n, (*x, false)),
                    _ => return None,
                };
            }
        }
        if c.captured
            .iter()
            .any(|(n, _)| !named.contains_key(n.as_str()))
        {
            return None;
        }
        let locals: BTreeSet<usize> = named.values().map(|&(x, _)| x).collect();
        for &x in origins
            .iter()
            .filter(|&x| !locals.contains(x) && !ctx.loan_marker(*x))
        {
            out.rest.insert(x);
            out.rest.extend(ctx.reach_atoms(flow, &BTreeSet::from([x])));
            out.writes_rest = true;
        }
        let (mut uses, mut seen) = (Vec::new(), HashSet::new());
        let mut calls: BTreeSet<&str> = BTreeSet::new();
        let mut known = true;
        walk::walk_block(&site.body, &mut |e| {
            let mut place = |p, by| {
                if seen.insert(std::ptr::from_ref::<Expr>(p)) {
                    uses.push((p, by));
                    known &= !matches!(p.kind, ExprKind::ReflectField(..));
                }
                let mut p: &Expr = p;
                while let ExprKind::Field(b, _) | ExprKind::Deref(b, _) = &p.kind {
                    seen.insert(std::ptr::from_ref::<Expr>(b));
                    p = b;
                }
            };
            match &e.kind {
                ExprKind::Borrow(m, p) => place(p, if m.is_mut() { Use::Write } else { Use::Lend }),
                ExprKind::Assign(p, _) => place(p, Use::Write),
                ExprKind::Match {
                    mode: MatchMode::Borrow(m),
                    scrutinee,
                    ..
                } => place(scrutinee, if m.is_mut() { Use::Write } else { Use::Lend }),
                ExprKind::Var(_) | ExprKind::Field(..) | ExprKind::Deref(..) => {
                    place(e, Use::Value)
                }
                ExprKind::Discard(x) | ExprKind::Forget(x) | ExprKind::Destroy { var: x, .. } => {
                    known &= !named.contains_key(x.as_str());
                }
                ExprKind::Call { callee, .. } => _ = calls.insert(callee),
                ExprKind::ReflectField(..) => known = false,
                ExprKind::Closure { moves, .. } => known &= moves.is_empty(),
                _ => {}
            }
        });
        if !known {
            return None;
        }
        // Another closure, called or handed on, reaches what that one does.
        let code = |x: usize, out: &mut Lent| -> Option<()> {
            let l = &ctx.locals[x];
            let c = l.closure.as_deref()?;
            self.captures(ctx, flow, c, flow.origins(x), out)
        };
        for n in calls {
            if let Some((x, met)) = named.get_mut(n) {
                *met = true;
                code(*x, out)?;
            }
        }
        for (p, by) in uses {
            let Some(root) = walk::place_root(p) else {
                continue;
            };
            let Some((x, met)) = named.get_mut(root) else {
                continue;
            };
            *met = true;
            if matches!(ctx.locals[*x].ty(), Ty::Fn(..)) {
                code(*x, out)?;
                continue;
            }
            self.names(ctx, flow, p, by, out)?;
        }
        if named.values().any(|&(_, met)| !met) {
            return None;
        }
        // What its body was found to write is at one of those places.
        let written: BTreeSet<usize> = (out.places.iter().filter(|p| p.written))
            .flat_map(|p| p.spots.iter())
            .flat_map(|s| ctx.spots_of((&s.base, &s.path), std::iter::empty()))
            .flat_map(|s| s.base)
            .collect();
        (c.assigned().is_subset(&written)).then_some(())
    }

    /// Adds place `p` as a closure's body uses it, and each borrow it goes through.
    fn names(&self, ctx: &Ctx, flow: &Flow, p: &Expr, by: Use, out: &mut Lent) -> Option<()> {
        let mut on = p;
        while let ExprKind::Field(b, _) | ExprKind::Deref(b, _) = &on.kind {
            let ty = self.pure_place(ctx, b)?.ty;
            if let Ty::Borrow(..) = &*ty {
                let spots = all_of(&self.loan_place(ctx, flow, b)?);
                out.places.push(Place {
                    spots,
                    route: self.route(ctx, flow, b),
                    written: false,
                });
            }
            on = b;
        }
        let ty = self.pure_place(ctx, p)?.ty.into_owned();
        let at = (self.loan_place(ctx, flow, p)?, self.route(ctx, flow, p));
        // One that it points elsewhere leads there when it runs again.
        if by == Use::Write && self.carries_borrow(&ty) {
            return None;
        }
        match &ty {
            Ty::Borrow(m, to, _) if by == Use::Value => {
                let excl = *m == Mutability::Mut;
                if excl && self.carries_borrow(to) {
                    return None;
                }
                let past = (
                    self.deref_place(ctx, flow, p)?,
                    self.route_past(ctx, flow, p, 1),
                );
                self.leads(ctx, flow, past, to, excl, out)?;
                let spots = all_of(&at.0);
                out.places.push(Place {
                    spots,
                    route: at.1,
                    written: false,
                });
                Some(())
            }
            _ if by == Use::Value && self.has_mut_borrow(&ty) => None,
            _ => {
                let written = by == Use::Write || by == Use::Value && !self.is_copy(&ty);
                self.leads(ctx, flow, at, &ty, written, out)
            }
        }
    }
}
