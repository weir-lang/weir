//! Loan targets: what place a borrow or a write lands on (`loan_place`, `borrow_target`,
//! `frontier`), what an `&mut` a value holds reaches (`mut_reach`, `holds_mut`), and what a value
//! may write (`value_writes`, `held_writes`). Storage judgements below the facts and the loans that
//! read them.

use super::*;
use loanstate::{Below, Loan, LoanPlace, Repoint, Route, Spot, Way, join_spot, known};
use std::borrow::Cow;

/// What the origins `frontier` reads are (`Checker::frontier`).
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Taken {
    /// A borrow's just taken or copied.
    Fresh,
    /// What storage holds, or a value read whole out of it.
    Stored,
    /// What storage holds, an `&` among it that code writes through (a `Mutex`): where only
    /// shared loans lend, too.
    Cell,
}

/// Storage nodes a store may land in, each with the type of the place stored into there, `None`
/// where no type says it.
pub(super) type Landed = BTreeSet<(usize, Option<Ty>)>;

impl<'p> Checker<'p> {
    /// A dereference of a borrow held where no place names it alone (a borrow behind a
    /// borrow): what `lp`'s storage borrows, whole.
    pub(super) fn deref_unknown(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        t: &Ty,
        mut lp: LoanPlace,
    ) -> Option<LoanPlace> {
        match t {
            Ty::Boxed(..) => {
                lp.path.push(Step::Deref);
                Some(lp)
            }
            _ => {
                let from = ctx.may_lie_in(&lp);
                let held = ctx.held_directly(flow, &from);
                Some(self.target_of(ctx, flow, (&held, t, &from), lp.through))
            }
        }
    }

    /// `lp`, the place `b`, dereferenced until it holds a struct (a field's auto-deref).
    fn auto_deref(&self, ctx: &Ctx, flow: &Flow, b: &Expr, lp: LoanPlace) -> Option<LoanPlace> {
        match self.deref_auto(ctx, flow, b, lp)? {
            (_, Ty::RRef(..) | Ty::Rc(..) | Ty::Gen(..) | Ty::Ptr(..)) => None,
            (lp, _) => Some(lp),
        }
    }

    /// `lp`, the place `b`, dereferenced through its borrows and boxes, with the type it then
    /// holds.
    fn deref_auto(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        b: &Expr,
        mut lp: LoanPlace,
    ) -> Option<(LoanPlace, Ty)> {
        let mut t = self.pure_place(ctx, b)?.ty.into_owned();
        let mut first = true;
        while let Ty::Borrow(_, inner, _) | Ty::Boxed(_, inner) = &t {
            let inner = (**inner).clone();
            // Past the first borrow, what holds the next one is no place of its own.
            lp = if first {
                self.deref_loan(ctx, flow, b, &t, lp)?
            } else {
                self.deref_unknown(ctx, flow, &t, lp)?
            };
            first = false;
            t = inner;
        }
        Some((lp, t))
    }

    /// The place `place` denotes for loans, or `None` where it lies behind a handle (`Ref`,
    /// `Rc`, `Gen`, a raw pointer): storage every copy of the handle reaches. A shared borrow
    /// past an `Rc` or `Arc` lends the place holding the handle instead (`holder_loan`).
    pub(super) fn loan_place(&self, ctx: &Ctx, flow: &Flow, place: &Expr) -> Option<LoanPlace> {
        match &place.kind {
            // The handler's state: what its fields borrow (`*self`) is a place of its own.
            ExprKind::Var(x) if x == "self" => Some(LoanPlace {
                base: match ctx.self_state {
                    Some(s) => BTreeSet::from([s]),
                    None => self.place_storage(ctx, flow, place),
                },
                ..LoanPlace::default()
            }),
            ExprKind::Var(_) => {
                let id = ctx.var_local(place)?;
                Some(LoanPlace {
                    base: BTreeSet::from([id]),
                    ..LoanPlace::default()
                })
            }
            ExprKind::Field(b, f) => {
                let lp = self.loan_place(ctx, flow, b)?;
                let mut lp = self.auto_deref(ctx, flow, b, lp)?;
                lp.path.push(Step::field(f));
                // In `finally` and drop glue a non-copy field of `self` is a node of its own
                // (`own_self_fields`), holding what it borrows: a place in it lies there too.
                let field = walk::self_field(place)
                    .and_then(|f| ctx.self_fields.as_ref().and_then(|m| m.get(f)));
                lp.base.extend(field);
                Some(lp)
            }
            // Any field of the reflected type: the whole value.
            ExprKind::ReflectField(b, _) => {
                let lp = self.loan_place(ctx, flow, b)?;
                self.auto_deref(ctx, flow, b, lp)
            }
            ExprKind::Deref(b, _) => self.deref_place(ctx, flow, b),
            _ => None,
        }
    }

    /// The place `*b` denotes for loans (`loan_place`): none past a handle, where no `&mut`
    /// held is written (W-Type clause 15).
    pub(super) fn deref_place(&self, ctx: &Ctx, flow: &Flow, b: &Expr) -> Option<LoanPlace> {
        let lp = self.loan_place(ctx, flow, b)?;
        let t = self.pure_place(ctx, b)?.ty.into_owned();
        self.deref_loan(ctx, flow, b, &t, lp)
    }

    /// `lp`, the place `b` of type `t`, dereferenced once.
    pub(super) fn deref_loan(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        b: &Expr,
        t: &Ty,
        mut lp: LoanPlace,
    ) -> Option<LoanPlace> {
        match t {
            Ty::Boxed(..) => {
                lp.path.push(Step::Deref);
                Some(lp)
            }
            Ty::Borrow(..) => Some(self.borrow_target(ctx, flow, b, lp)),
            _ => None,
        }
    }

    /// Whether an `&mut` `t` may point at the place `loan` lends, by the type of that place:
    /// where no type is known, it may.
    fn lies_in(&self, ctx: &Ctx, loan: &Loan, t: Option<&Ty>) -> bool {
        let mut places = loan.base.difference(&loan.behind).peekable();
        places.peek().is_none()
            || places.any(|&x| match (t, ctx.stood_ty(x)) {
                (Some(t), Some(s)) => self.may_write_at(t, s, &loan.path),
                _ => true,
            })
    }

    /// The loans a pointer of type `t`, an `&mut`, that holds `loan` may be lent by where `loan`
    /// lends one of several places (`LoanPlace::lent_by`): those `loan` was taken through whose
    /// place it may point at.
    pub(super) fn lending(&self, ctx: &Ctx, loan: &Loan, t: Option<&Ty>) -> Vec<usize> {
        if t.is_none() || known(&loan.path).len() == loan.path.len() {
            return Vec::new();
        }
        (loan.via.iter().copied())
            .filter(|l| (ctx.nodes.loans.get(l)).is_some_and(|l| l.excl && self.lies_in(ctx, l, t)))
            .collect()
    }

    /// The place a borrow value holding `origins` lends: the place of its own loan (not one
    /// taken through it, nor one held in what it points to), else the storage it points to
    /// directly: whole when it holds no loan of its own, at a path no loan knows when it holds
    /// several or may point besides at storage no loan lends (an `&mut` parameter's referent
    /// or a clause's frame, which a parameter reassigned on one path only still points to);
    /// `through` gains its own loans and every exclusive loan it reaches. An exclusive loan
    /// held behind its own (an element range's, a reborrow's, a stored `&mut`'s) is one a
    /// write through it is made through; no write is made through a shared one. Of an `&mut`
    /// (`mutable`) only the exclusive own loans lend where it points; a write through its one
    /// own loan also goes through the exclusive loans that one was taken through (its `via`),
    /// as through an `&mut p` operand's (`operand_target`): an element range lent from a view
    /// of `m.keys` writes through the loan `m` holds, never against it. With `point`, an `&mut`
    /// of the borrow's pointee: an own loan no place of which a borrow of that type can point
    /// into directly is one the borrow was read from (`**e` out of an iterator's `&mut arr`,
    /// the `&mut Int` it reads lying in no `[&mut Int; 1]`), as a frontier's (`frontier`): it
    /// names no place, and the borrow points where that type does below it (decision 15303).
    pub(super) fn target_of(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (origins, ty, from): (&BTreeSet<usize>, &Ty, &BTreeSet<usize>),
        mut through: BTreeSet<usize>,
    ) -> LoanPlace {
        // Where a borrow may point directly is asked of an `&mut` of its pointee, whichever it is.
        let (mutable, points) = match ty {
            Ty::Borrow(m, pointee, _) => (
                *m == Mutability::Mut,
                Some(Ty::Borrow(Mutability::Mut, pointee.clone(), None)),
            ),
            _ => (false, None),
        };
        let points = points.as_ref();
        let point = points.filter(|_| mutable);
        // A holder loan (K5) lends the handle's holder, never where the value points.
        let unheld: BTreeSet<usize>;
        let origins = match origins.iter().any(|&x| ctx.holder(x)) {
            true => {
                unheld = (origins.iter().copied())
                    .filter(|&x| !ctx.holder(x))
                    .collect();
                &unheld
            }
            false => origins,
        };
        let own = ctx.loans_held_in(flow, origins, from);
        let itself = own.clone();
        // A write lands past what the place was read out of, where a capture may have been given
        // that: `may_lie_in` read what it holds.
        through.retain(|l| !ctx.may_hold_only(l));
        through.extend(own.iter().copied());
        let excl = |x: &usize| ctx.nodes.loans.get(x).is_some_and(|l| l.excl);
        // One the pointer may hold, or not, is gone through where `point`, the `&mut` written
        // through, may point there by its type: a holder's `&mut` lends nothing to a write
        // beside it (`(*pc).k = 5`, `pc: &mut Cur`, `Cur { at: &mut Int, k: Int }`). Where none
        // is said, where the value holds it itself or was taken through it, never where storage
        // it points to holds it.
        let given = |x: &usize| ctx.may_hold_only(x);
        let held: BTreeSet<usize> = (flow.reach(origins).into_iter())
            .filter(|x| excl(x) && given(x))
            .collect();
        // What it reaches past what it holds is another holder's: `*t` holding what `*p` is,
        // which holds `&mut *t` (decision 15833).
        through.extend(ctx.gone_past(&own).into_iter().filter(excl));
        let fits = |s: &Spot| {
            (s.base.iter()).any(|&b| match (point, ctx.stood_ty(b)) {
                (Some(t), Some(ty)) => self.may_write_at(t, ty, &s.path),
                _ => true,
            })
        };
        let mut may: BTreeMap<Way, Spot> = BTreeMap::new();
        if !held.is_empty() {
            let mut direct: BTreeSet<usize> = origins.intersection(&held).copied().collect();
            if point.is_none() {
                direct = &direct - &ctx.held_below(flow, origins, from);
            }
            may = ctx.given_whole(&direct);
            // One a callee handed on, or a borrow of a part, points below the place lent, unless
            // its type leaves no part to point at (`r = get(&mut b)`).
            let whole = |s: &Spot| {
                (s.base.iter()).all(|&b| {
                    let ty = (ctx.stood_ty(b)).and_then(|ty| self.ty_at_path(ty, &s.path));
                    match (point, ty) {
                        (Some(t), Some(ty)) => self.idx.points_whole(t, &ty),
                        _ => false,
                    }
                })
            };
            for (&(g, _), s) in &mut may {
                let given = ctx.nodes.loans[&g].repoint == Some(Repoint::Given);
                if given && s.path.last() != Some(&Step::Any) && !whole(s) {
                    s.path.push(Step::Any);
                }
            }
        }
        // Taken through one, it lends below it what it does below its own.
        for l in ctx.top_loans(&own) {
            for (&(g, by), s) in &ctx.nodes.loans[&l].may {
                let by = if by == g { l } else { by };
                join_spot(&mut may, (g, by), s.clone());
            }
        }
        may.retain(|_, s| fits(s));
        through.extend(may.keys().map(|&(g, _)| g));
        // Of an `&mut`, only exclusive loans: no `&mut` points into storage only shared loans
        // lend (W-Type clause 15; decision 7351). One held below is the value's own as well where
        // its type may point there: a callee may have stored either in either (`t` handed beside
        // `&mut h`), so the write lands in both, and goes through both.
        let lies_in = |l: &usize, t: Option<&Ty>| self.lies_in(ctx, &ctx.nodes.loans[l], t);
        let held = match from.is_empty() {
            true => Taken::Fresh,
            false => Taken::Stored,
        };
        let below = |l: &usize| {
            (ctx.nodes.loans.get(l))
                .is_some_and(|loan| !loan.holder && loan.repoint.is_none() && !loan.base.is_empty())
                && held == Taken::Stored
                && !own.contains(l)
                && points.is_some()
                && lies_in(l, points)
        };
        let mut own: Vec<usize> = (origins.iter().copied())
            .filter(|l| own.contains(l) && lies_in(l, point) || below(l))
            .filter(|l| !mutable || excl(l))
            .collect();
        let kept = ctx.outermost(own.clone());
        // One taken through another says where that one points only as far as it covers its
        // place: of the `&mut`s a table holds, the rows' was taken through the cells' (each row
        // holds one) and lends other storage.
        let covers = |l: usize| {
            let at = &ctx.nodes.loans[&l];
            (at.base.difference(&at.behind))
                .all(|x| kept.iter().any(|k| ctx.nodes.loans[k].base.contains(x)))
        };
        own.retain(|&l| kept.contains(&l) || !covers(l));
        through.extend(own.iter().copied());
        through.extend(ctx.gone_past(&own).into_iter().filter(excl));
        // Storage no loan lends: an `&mut` parameter's referent, a clause's frame, and a
        // handler's state, which an op result borrows without a loan of its own (decision 3893).
        let loanless = |x: &usize| {
            matches!(
                ctx.locals[*x].kind,
                LocalKind::Referent | LocalKind::Frame | LocalKind::State
            )
        };
        let mut storage = self.frontier(ctx, flow, (points, held), origins);
        storage.retain(|&y| !ctx.loan_marker(y) && !ctx.shape_node(y));
        if !own.is_empty() {
            storage.retain(loanless);
            storage.extend(own.iter().flat_map(|l| &ctx.nodes.loans[l].base));
        }
        // A parameter's referent the loan was taken past, all it lends lying behind it, is no
        // place an `&mut` of a part's type points to beside it (`&mut *it.s`, whose value holds
        // `*it` too): what points into it without a loan was moved out of the parameter, which
        // ends every other borrow of it. A cursor that may still be the parameter itself has its
        // whole type (`cur = &mut *cur.next`).
        let passed = |x: &usize, l: usize| {
            let part = match (point, ctx.stood_ty(*x)) {
                (Some(Ty::Borrow(_, to, _)), Some(s)) => !self.idx.may_be_whole(to, s),
                _ => false,
            };
            part && ctx.locals[*x].kind == LocalKind::Referent
                && (ctx.nodes.loans[&l].base).is_subset(&flow.reach(flow.origins(*x)))
        };
        if let Some(l) = ctx.direct_loan(&own)
            && (storage.iter()).all(|x| ctx.nodes.loans[&l].base.contains(x) || passed(x, l))
        {
            let loan = &ctx.nodes.loans[&l];
            let mut path = loan.path.clone();
            let mut below = loan.under(l);
            // A value holding a loan of what holds `l`, not `l` itself (`q = get(&mut r)`, `l`
            // the loan `r` holds), points some unknown steps below `l`'s place.
            let past = ctx.gone_past(&[l]);
            let holds_l = |m: &&usize| {
                let m = &ctx.nodes.loans[*m];
                (m.base.difference(&m.behind)).any(|&x| flow.reach(flow.origins(x)).contains(&l))
            };
            if (itself.iter().filter(|m| **m != l && !past.contains(m))).any(|m| holds_l(&m)) {
                if path.last() != Some(&Step::Any) {
                    path.push(Step::Any);
                }
                let mut top = ctx.top_loans(&itself);
                below = match (top.next(), top.next()) {
                    (Some(of), None) => vec![Below {
                        of,
                        depth: path.len(),
                    }],
                    _ => Vec::new(),
                };
            }
            if !may.is_empty() {
                below.clear();
            }
            return LoanPlace {
                base: loan.base.clone(),
                behind: loan.behind.clone(),
                depth: Some(path.len()),
                path,
                below,
                route: None,
                through,
                may,
                lent_by: self.lending(ctx, loan, point),
            };
        }
        let is_loan = |x: usize| ctx.loan_marker(x);
        // What a capture may have been given is a place of its own (`ended_by`), where no loan
        // of the value lends that storage too.
        let named: BTreeSet<usize> = (may.values())
            .flat_map(|s| s.base.iter().copied())
            .filter(|x| !own.iter().any(|l| ctx.nodes.loans[l].base.contains(x)))
            .collect();
        if !storage.is_subset(&named) {
            storage.retain(|x| !named.contains(x));
        }
        let base = if storage.is_empty() {
            origins.iter().copied().filter(|&y| !is_loan(y)).collect()
        } else {
            storage
        };
        let path = if own.is_empty() {
            Vec::new()
        } else {
            vec![Step::Any]
        };
        LoanPlace {
            base,
            behind: BTreeSet::new(),
            depth: Some(path.len()),
            path,
            through,
            may,
            below: Vec::new(),
            route: None,
            lent_by: own,
        }
    }

    /// The route `place` is written by. A local holding one loan that has a route itself
    /// (`Flow::routes`) goes on from there.
    pub(super) fn route(&self, ctx: &Ctx, flow: &Flow, place: &Expr) -> Option<Route> {
        match &place.kind {
            ExprKind::Var(_) => {
                // A captured one leads where it did outside, if nothing may have been put there
                // since: another run of the body, or other code that reaches it (`Loan::repoint`).
                let led = |x: &usize| {
                    !ctx.locals[*x].captured
                        || !flow.origins(*x).iter().any(|l| ctx.may_hold_only(l))
                };
                let of = ctx.var_local(place).filter(led)?;
                Some(match flow.routes.get(&of) {
                    Some(part) => part.clone(),
                    None => Route::to(of),
                })
            }
            ExprKind::Field(b, f) => {
                let mut r = self.route_past(ctx, flow, b, usize::MAX)?;
                r.at.push(Step::field(f));
                Some(r)
            }
            ExprKind::Deref(b, _) => self.route_past(ctx, flow, b, 1),
            _ => None,
        }
    }

    /// The route to what place `b` leads to, through at most `most` boxes and borrows.
    pub(super) fn route_past(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        b: &Expr,
        most: usize,
    ) -> Option<Route> {
        let mut r = self.route(ctx, flow, b)?;
        let ty = self.pure_place(ctx, b)?.ty;
        let mut lp = self.loan_place(ctx, flow, b)?;
        let mut t = &*ty;
        for n in 0..most {
            let to = match t {
                Ty::Boxed(_, to) => {
                    r.at.push(Step::Deref);
                    to
                }
                Ty::Borrow(_, to, _) => {
                    let held = match &b.kind {
                        _ if n > 0 => None,
                        ExprKind::Var(_) => {
                            (ctx.var_local(b)).and_then(|x| self.held_route(ctx, flow, x))
                        }
                        ExprKind::Field(..) => self.held_by(ctx, flow, b),
                        _ => None,
                    };
                    if let Some(held) = held {
                        r = held;
                    } else {
                        // Where the borrow may lie elsewhere, a write there is not seen.
                        if !lp.may.is_empty() || lp.base.is_empty() {
                            return None;
                        }
                        r.at.push(Step::Deref);
                        r.by.extend(lp.base.iter().copied());
                    }
                    to
                }
                _ if most == usize::MAX => break,
                _ => return None,
            };
            lp = match n {
                0 => self.deref_loan(ctx, flow, b, t, lp),
                _ => self.deref_unknown(ctx, flow, t, lp),
            }?;
            t = to;
        }
        Some(r)
    }

    /// The way to what the one `&mut` that a local holds leads to, `b` being its place there: no
    /// field of the local says more than the loan the `&mut` holds.
    fn held_by(&self, ctx: &Ctx, flow: &Flow, b: &Expr) -> Option<Route> {
        let mut root = b;
        while let ExprKind::Field(of, _) = &root.kind {
            root = of;
        }
        let x = ctx.var_local(root).filter(|&x| !ctx.locals[x].captured)?;
        if flow.routes.is_empty() || flow.routes.contains_key(&x) {
            return None;
        }
        let mut held = Vec::new();
        self.borrow_positions(ctx.locals[x].ty(), &mut held);
        matches!(held[..], [Ty::Borrow(Mutability::Mut, ..)])
            .then(|| self.way_behind(ctx, flow, x))
            .flatten()
    }

    /// The way to all that the value in local `x` leads to by the `&mut`s it holds: some steps,
    /// unknown, past where that value was named from, or past what the one loan it holds lends.
    /// `None` where it holds several that do not say the same, one that says nothing, or one it
    /// may hold or not (`Loan::repoint`).
    pub(super) fn way_behind(&self, ctx: &Ctx, flow: &Flow, x: usize) -> Option<Route> {
        // One that was given another `&mut`, or may have been, leads there too.
        if flow.routes.is_empty() || flow.origins(x).iter().any(|l| ctx.may_hold_only(l)) {
            return None;
        }
        let mut r = match flow.routes.get(&x) {
            Some(part) => part.clone(),
            None => self.held_route(ctx, flow, x)?,
        };
        if r.at.last() != Some(&Step::Any) {
            r.at.push(Step::Any);
        }
        Some(r)
    }

    /// Of `atoms`, what code holding `by` reaches by a known way alone, with each way, and the rest:
    /// what is `lost`, and what something it holds leads to by no way known. A local leads where
    /// the `&mut`s in it do (`way_behind`), a loan where it lends.
    pub(super) fn ways_to(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (by, lost): (&BTreeSet<usize>, &BTreeSet<usize>),
        atoms: &BTreeSet<usize>,
    ) -> (BTreeSet<usize>, Vec<(BTreeSet<usize>, Route)>) {
        let mut rest = atoms.clone();
        let mut ways = Vec::new();
        if flow.routes.is_empty() {
            return (rest, ways);
        }
        let holds = |x: &usize| {
            let l = &ctx.locals[*x];
            matches!(l.kind, LocalKind::Var(_)) && self.has_mut_borrow(l.ty())
        };
        // A closure leads where what it captured does.
        let mut by = by.clone();
        let mut work: Vec<usize> = by.iter().copied().collect();
        while let Some(x) = work.pop() {
            if matches!(ctx.locals[x].ty(), Ty::Fn(..)) {
                work.extend((flow.origins(x).iter().copied()).filter(|&o| by.insert(o)));
            }
        }
        let holders: Vec<usize> = by.iter().copied().filter(holds).collect();
        let held: BTreeSet<usize> = (holders.iter())
            .flat_map(|&x| flow.reach(flow.origins(x)))
            .collect();
        let loans: Vec<usize> = (by.iter().copied())
            .filter(|x| ctx.nodes.loans.contains_key(x) && !held.contains(x))
            .collect();
        // What else it holds says nothing of its way.
        let mut lost = lost.clone();
        let told = |x: &usize| {
            holds(x) || ctx.nodes.loans.contains_key(x) || matches!(ctx.locals[*x].ty(), Ty::Fn(..))
        };
        for x in by.iter().filter(|x| !told(x)) {
            lost.extend(flow.reach(flow.origins(*x)));
        }
        let mut leads = |reached: BTreeSet<usize>, way: Option<Route>| {
            let led: BTreeSet<usize> = (reached.intersection(atoms).copied())
                .filter(|&x| ctx.locals[x].kind != LocalKind::Loan)
                .collect();
            match way {
                _ if led.is_empty() => {}
                Some(way) => ways.push((led, way)),
                None => lost.extend(led),
            }
        };
        for &x in &holders {
            let reached = flow.reach(flow.origins(x));
            leads(reached, self.way_behind(ctx, flow, x));
        }
        for l in ctx.top_loans(&loans) {
            let loan = &ctx.nodes.loans[&l];
            let mut reached = ctx.contents(flow, &loan.base);
            reached.extend(loan.base.union(&loan.behind));
            // One of a holder whole reaches what that leads to, and the holder itself, which no
            // way says.
            let mut lent = loan.base.iter().copied();
            let whole = match (lent.next(), lent.next()) {
                (Some(x), None) if holds(&x) => Some(x),
                _ => None,
            };
            let way = match flow.routes.get(&l).cloned() {
                Some(mut r) => {
                    r.at.push(Step::Any);
                    Some(r)
                }
                None => whole.and_then(|x| {
                    reached.remove(&x);
                    self.way_behind(ctx, flow, x)
                }),
            };
            leads(reached, way);
        }
        for (led, _) in &mut ways {
            led.retain(|x| !lost.contains(x));
            rest.retain(|x| !led.contains(x));
        }
        ways.retain(|(led, _)| !led.is_empty());
        (rest, ways)
    }

    /// The route of the one loan local `x` holds, where it points nowhere else.
    fn held_route(&self, ctx: &Ctx, flow: &Flow, x: usize) -> Option<Route> {
        if flow.routes.is_empty() {
            return None;
        }
        let held = flow.origins(x);
        let own = ctx.own_loans(flow, held);
        // One of two branches took each: they say the same, or nothing.
        let own = match ctx.direct_loan(&own) {
            Some(l) => vec![l],
            None => own,
        };
        let r = flow.routes.get(own.first()?)?;
        // What the unit received no loan stands for, if the route does not lead by it.
        let lent = |x: &usize| {
            matches!(
                ctx.locals[*x].kind,
                LocalKind::Element | LocalKind::Variant | LocalKind::Generation | LocalKind::Loan
            ) || r.by.contains(x)
                || own.iter().any(|l| ctx.nodes.loans[l].base.contains(x))
        };
        (own.iter().all(|l| flow.routes.get(l) == Some(r)) && held.iter().all(lent))
            .then(|| r.clone())
    }

    /// What a value holding `origins` may point at directly, its frontier, kept apart from what
    /// it reaches (decision 1141). Its own loans (those held behind no other origin) point at
    /// their places, not at their `behind` storage, and what lies behind those it reaches; what
    /// a live shared loan held behind an origin lends whole no live `&mut` points at (R-Loan,
    /// W-Type clause 15), but for one taken through an exclusive loan (`&*m`), or through an
    /// `&mut` the unit received, which no loan here says (`received_mut`); a loan held
    /// behind an origin is that origin's. A holder loan (K5) says nothing of where its value
    /// points: it is none of these.
    /// With `ty`, the type of the value stored or written through (`value_writes`), a node one
    /// type says (`storage_ty`) is pointed at only through the borrows a write goes through
    /// (`may_write_into`), any other only if it has one; an own loan's place the type cannot
    /// point into is a place the value was read from (`get(&mut h0)` returning `&mut **s`,
    /// `pick(&mut m)` returning `*b`), not one it points at: what lies under that place stays,
    /// for a store (R-Store clause 9) and a write (R-Loan clause 15) alike. A handler instance
    /// is none: what depends on it uses it (an owner its backing, `Ctx::enters`), and no write
    /// lands on it (decision 1580). Nothing else is inferred from what reaches what: a re-point
    /// target or a `fn` value's capture holds no loan.
    /// A borrow just taken or copied (`fresh`) points where its own loan says, and what else it
    /// depends on lies below that. What storage holds (`stored`) grew by weak stores, so no order
    /// says which of two it points at.
    pub(super) fn frontier(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (ty, held): (Option<&Ty>, Taken),
        origins: &BTreeSet<usize>,
    ) -> BTreeSet<usize> {
        let behind: BTreeSet<usize> = (origins.iter().copied())
            .flat_map(|y| flow.reach(flow.origins(y)))
            .collect();
        let frozen = |l: usize| {
            let mut work = vec![l];
            let mut seen = BTreeSet::new();
            while let Some(v) = work.pop() {
                match ctx.nodes.loans.get(&v) {
                    Some(loan) if !loan.excl && !loan.holder => {
                        work.extend(loan.via.iter().copied().filter(|&w| seen.insert(w)))
                    }
                    _ => return false,
                }
            }
            ctx.nodes.loans[&l].path.is_empty()
        };
        let lent: BTreeSet<usize> = (behind.iter().copied())
            .filter(|&l| frozen(l))
            .flat_map(|l| ctx.nodes.loans[&l].base.iter().copied())
            .filter(|&x| !ctx.received_mut(x))
            .collect();
        let points = |x: usize| match (ty, ctx.stood_ty(x)) {
            (Some(t), Some(s)) => self.idx.may_write_into(t, s),
            (Some(t), None) => self.has_mut_borrow(t),
            (None, _) => true,
        };
        // A borrow of the type points there at a part this code sees: beside an own loan's place
        // then, whatever that holds (a callee may have stored either in either).
        let mut at = Vec::new();
        if let (Some(t), Taken::Stored | Taken::Cell) = (ty, held) {
            self.borrow_positions(t, &mut at);
            at.retain(|b| matches!(b, Ty::Borrow(..)));
        }
        let borrowed = |x: usize| {
            (ctx.stood_ty(x)).is_some_and(|s| {
                at.iter().any(|b| {
                    matches!(b, Ty::Borrow(_, t, _) if self.idx.points_in_sight(t, s))
                        && self.idx.may_write_into(b, s)
                })
            })
        };
        let own: BTreeSet<usize> = (origins.iter().copied())
            .filter(|l| !behind.contains(l))
            .filter_map(|l| {
                (ctx.nodes.loans.get(&l)).filter(|loan| !loan.holder && loan.repoint.is_none())
            })
            .flat_map(|loan| loan.base.difference(&loan.behind).copied())
            .collect();
        let under: BTreeSet<usize> = (own.iter().copied())
            .filter(|&b| points(b))
            .flat_map(|b| flow.reach(flow.origins(b)))
            .collect();
        // A range whose elements it cannot point into stands for what is reached through them
        // (R-Disjoint): there it points where its own loans of that lend, or anywhere.
        let past_ranges: Vec<usize> = (origins.iter().copied())
            .filter(|&x| ctx.is_element(x) && !points(x))
            .flat_map(|e| {
                let below: BTreeSet<usize> = (ctx.contents(flow, &BTreeSet::from([e])).into_iter())
                    .filter(|&x| !ctx.loan_marker(x))
                    .collect();
                match own.is_disjoint(&below) {
                    true => below,
                    false => &below & &own,
                }
            })
            .collect();
        // A capability's state with holder positions stands for storage its ops hand out
        // (R-Store clause 15): an op result may point into it directly beside a borrow
        // parameter's place, whose storage the same perform may have made reach it.
        let lent_state =
            |x: usize| ctx.locals[x].kind == LocalKind::State && self.state_holds(ctx, x);
        let beside =
            |x: usize| own.contains(&x) || !under.contains(&x) || lent_state(x) || borrowed(x);
        (origins.iter().copied())
            .chain(past_ranges)
            .filter(|x| held == Taken::Cell || !lent.contains(x))
            .filter(|&x| !(behind.contains(&x) && ctx.loan_marker(x)))
            .filter(|&x| ctx.locals[x].kind != LocalKind::Instance && points(x) && beside(x))
            .collect()
    }

    /// The storage a borrow holding `origins` points to directly: its frontier's storage
    /// (`frontier`, no type said).
    pub(super) fn direct_storage(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        origins: &BTreeSet<usize>,
    ) -> BTreeSet<usize> {
        (self
            .frontier(ctx, flow, (None, Taken::Fresh), origins)
            .into_iter())
        .filter(|&y| !ctx.loan_marker(y))
        .collect()
    }

    /// What the borrow held at place `b` (whose own place is `held`) lends: its loan's place
    /// when it holds one loan, else the storage it points to, whole. A borrow held in an
    /// element range points where the storage it lends from holds borrows of, not into that
    /// storage, which the range's own origins name too. An `&mut` held where several own loans
    /// are (a holder `S { m: &mut p.x, a: &p.y }`) points where its exclusive ones lend, never
    /// at a place only a shared one lends, which that loan freezes (W-Type clause 15; R-Loan
    /// clause 15): distinct fields of one storage do not overlap (clause 14).
    pub(super) fn borrow_target(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        b: &Expr,
        held: LoanPlace,
    ) -> LoanPlace {
        // A field of `self` no local holds points into `*self` (below), never wherever `self`'s
        // storage reaches: one not declared `mut` is never re-pointed.
        let place = self.pure_place(ctx, b);
        let ty = place.as_ref().map_or(&Ty::Error, |p| &*p.ty);
        // Of several storages a place may lie in, the borrow is read out of one that holds a
        // borrow of its type: `r.h` of `r = id(&mut g)` out of `g`, not out of the struct behind.
        let mut from = ctx.may_lie_in(&held);
        if from.len() > 1 {
            let stores = |x: &usize| ctx.stood_ty(*x).is_none_or(|s| self.idx.may_store(s, ty));
            if from.iter().any(stores) {
                from.retain(stores);
            }
        }
        let mut origins = match walk::self_field(b).is_some() {
            true => Cow::Owned(BTreeSet::new()),
            false => Cow::Owned(ctx.held_directly(flow, &from)),
        };
        ctx.only_field(b, &mut origins);
        let frozen = walk::self_field(b).is_some_and(|f| ctx.frozen_field(f));
        let LoanPlace { base, through, .. } = held;
        // An `&mut` read out of the place (`u = *e`) is judged by its type (`target_of`); a shared
        // borrow keeps every own loan, as a handle's storage past it lends none (W-Type clause 15).
        let mut lp = self.target_of(ctx, flow, (&origins, ty, &from), through);
        ctx.state_target(&base, frozen, &mut lp);
        lp
    }

    /// Whether a write through storage node `x` may reach past it, through an `&mut` it holds:
    /// by its type, but handler storage has no type of its own (`handler_storage`): `self`
    /// holds its fields, glue's `self` is the struct it destroys (a field that is itself an
    /// `&mut` points at `*self`, hole 7690), and `*self` holds an `&mut` where a stand-in below
    /// it is one (`receive_self`).
    pub(super) fn holds_mut(&self, ctx: &Ctx, flow: &Flow, x: usize) -> bool {
        let pointed = |n: usize| self.local_has_mut_borrow(&ctx.locals[n]);
        // A stand-in is what one borrow position points to: its own value, not the borrow.
        let typed = |n: usize| match (ctx.locals[n].kind, ctx.stood_ty(n)) {
            (LocalKind::Referent, Some(t)) => self.has_mut_borrow(t),
            _ => pointed(n),
        };
        if ctx.self_state == Some(x) {
            return match (&ctx.self_ty, &ctx.clause) {
                (Some(t), _) => self.has_mut_borrow(t),
                (None, Some(c)) => c.fields.iter().any(|p| self.has_mut_borrow(&p.ty)),
                (None, None) => false,
            };
        }
        typed(x) || (ctx.self_deps == Some(x) && flow.origins(x).iter().any(|&n| pointed(n)))
    }

    /// `seen` and the storage behind the `&mut`s its nodes hold, followed on through the `&mut`s
    /// that storage holds (`holds_mut`): each holder's frontier (R-Store clause 9) of what it
    /// holds (`held_in`), judged by the holder's storage type. The one walk of where a write
    /// through an `&mut` lands, however reached (R-Loan clause 15): a call's `write_behind` and
    /// code handed a value (`value_writes`). An element range is walked past through what its
    /// elements hold, never through the storage they lie in (R-Disjoint).
    pub(super) fn mut_reach(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        mut seen: BTreeSet<usize>,
    ) -> BTreeSet<usize> {
        let mutable = |x: usize| self.holds_mut(ctx, flow, x);
        let mut work: Vec<usize> = seen.iter().copied().filter(|&x| mutable(x)).collect();
        while let Some(o) = work.pop() {
            // A node depending on itself (R-Escape clause 4) holds no storage through that mark:
            // what its origins reach is not behind its own `&mut`s.
            let mut held = ctx.held_in(flow, o);
            if held.contains(&o) {
                held.to_mut().remove(&o);
            }
            // Nor does an element whose own writers are cells, written where they are, lead back to
            // the storage it lies in, where one stand-in is that and what its cells point to.
            if ctx.is_element(o) && ctx.stood_ty(o).is_some_and(|t| !self.exclusive_mut(t)) {
                for s in ctx
                    .element_storage(o)
                    .filter(|s| held.contains(s))
                    .collect::<Vec<_>>()
                {
                    held.to_mut().remove(&s);
                }
            }
            // A stand-in is written through by its own type, not that of the borrow to it: a
            // `*m` of shared borrows holds no writer (A-loan-shared-behind-param).
            for x in self.frontier(ctx, flow, (ctx.stood_ty(o), Taken::Stored), &held) {
                if seen.insert(x) && mutable(x) {
                    work.push(x);
                }
            }
        }
        seen
    }

    /// Where a store of type `at` at the end of a walk, `lp`, lands: the storage it ends in, or
    /// may. An element range it ends in is part of what it lends from, which so gains the store.
    /// A capability's state it ends in stands for what the capability's ops lend, so for what an
    /// instance's fields borrow (R-Store clause 15), at steps no one names.
    pub(super) fn landing(&self, ctx: &Ctx, flow: &Flow, lp: &LoanPlace, at: &Ty) -> Landed {
        let mut nodes = ctx.may_lie_in(lp);
        let sources: BTreeSet<usize> = (nodes.iter())
            .flat_map(|&x| ctx.element_ancestors(x))
            .flat_map(|e| ctx.nodes.elements[&e].of.iter().copied())
            .filter(|&x| !ctx.loan_marker(x))
            .collect();
        nodes.extend(sources);
        let through = Ty::Borrow(Mutability::Mut, Box::new(at.clone()), None);
        let lent: BTreeSet<usize> = (nodes.iter())
            .filter(|&&x| ctx.locals[x].kind == LocalKind::State)
            .flat_map(|&x| self.lent_by_state(ctx, flow, x))
            .filter(|&x| (ctx.stood_ty(x)).is_none_or(|t| self.idx.may_write_into(&through, t)))
            .collect();
        nodes.extend(lent);
        (nodes.into_iter()).map(|x| (x, Some(at.clone()))).collect()
    }

    /// What capability state `s` holds: a known instance's what its fields borrow (`op_deps`).
    fn held_by_state(&self, ctx: &Ctx, flow: &Flow, s: usize) -> BTreeSet<usize> {
        let lends = self.state_holds(ctx, s);
        (flow.origins(s).iter())
            .flat_map(|&x| match ctx.locals[x].kind {
                LocalKind::Instance if lends => flow.origins(x).clone(),
                _ => BTreeSet::from([x]),
            })
            .collect()
    }

    /// The storage an op of the capability of state `s` may lend besides it: what the state
    /// holds points to, and on through the `&mut`s there.
    fn lent_by_state(&self, ctx: &Ctx, flow: &Flow, s: usize) -> BTreeSet<usize> {
        let held = self.held_by_state(ctx, flow, s);
        let first = self.frontier(ctx, flow, (None, Taken::Stored), &held);
        let mut out = self.mut_reach(ctx, flow, first);
        out.retain(|&x| !ctx.loan_marker(x));
        out
    }

    /// Where a value of type `t` holding `held` is written through, one dereference: at each of
    /// its `&mut`s, or an `&` to storage written through it, the storage that borrow may point
    /// to directly, with the type it points at.
    pub(super) fn written_past(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        t: &Ty,
        held: &BTreeSet<usize>,
    ) -> Landed {
        let mut out = Landed::new();
        // An opaque part (a type parameter's value) may be any borrow to code that knows it: an
        // op's clause, a callback.
        if self.carries_borrow(t) && self.idx.opaque_in(t) {
            let all = flow.reach(held).into_iter();
            out.extend(all.filter(|&x| !ctx.loan_marker(x)).map(|x| (x, None)));
        }
        let mut positions = Vec::new();
        self.borrow_positions(t, &mut positions);
        for b in &positions {
            let Ty::Borrow(m, pointee, _) = b else {
                continue;
            };
            let taken = match m {
                Mutability::Mut => Taken::Stored,
                Mutability::Shared if !self.idx.cell_in(pointee) => continue,
                Mutability::Shared => Taken::Cell,
            };
            let through = Ty::Borrow(Mutability::Mut, pointee.clone(), None);
            out.extend(
                (self
                    .frontier(ctx, flow, (Some(&through), taken), held)
                    .into_iter())
                .filter(|&x| !ctx.loan_marker(x))
                .map(|x| (x, Some((**pointee).clone()))),
            );
        }
        out
    }

    /// `landed` and where a callee handed it may store past it, one dereference at a time by
    /// the types of the places there (`written_past`): the holder positions below (R-Store
    /// clause 14). Never past a shared borrow, whose referent is frozen (W-Type clause 15), but
    /// one to storage written through it. Past storage no type says, all it reaches. A place is
    /// entered once per type; once per declaration in a program with an expansive cycle, whose
    /// types grow at each step (W-Type clause 13, `Index::once`). A range of elements is
    /// storage of what lends it, which gains with it (clause 9), as at a store here (`landing`).
    pub(super) fn store_reach(&self, ctx: &Ctx, flow: &Flow, landed: &Landed) -> Landed {
        let key = |at: &Option<Ty>| at.as_ref().map(|t| self.idx.once(t));
        let entered = |seen: &Landed, (y, at): &(usize, Option<Ty>)| {
            !self.idx.finite() && {
                let at = key(at);
                seen.iter().any(|(x, t)| x == y && key(t) == at)
            }
        };
        let lying = |of: &Landed| -> Vec<(usize, Option<Ty>)> {
            (of.iter())
                .flat_map(|(y, at)| ctx.element_storage(*y).map(|s| (s, at.clone())))
                .collect()
        };
        let mut seen: Landed = landed.iter().cloned().chain(lying(landed)).collect();
        let mut work: Vec<(usize, Option<Ty>)> = seen.iter().cloned().collect();
        while let Some((x, at)) = work.pop() {
            let held = match ctx.locals[x].kind {
                LocalKind::State => self.held_by_state(ctx, flow, x),
                LocalKind::SelfState => ctx.held_in(flow, x).into_owned(),
                _ => ctx.held_directly(flow, &BTreeSet::from([x])),
            };
            let past = match at.as_ref().or(ctx.stood_ty(x)) {
                Some(t) => self.written_past(ctx, flow, t, &held),
                None if ctx.locals[x].kind == LocalKind::State => {
                    (self.lent_by_state(ctx, flow, x).into_iter())
                        .map(|y| (y, None))
                        .collect()
                }
                None => (flow.reach(&held).into_iter()).map(|y| (y, None)).collect(),
            };
            let lying = lying(&past);
            for y in past.into_iter().chain(lying) {
                if !entered(&seen, &y) && seen.insert(y.clone()) {
                    work.push(y);
                }
            }
        }
        seen
    }

    /// What a value may write when the code it is handed to runs: a closure's written and `&mut`
    /// captures, what an `&mut` or an instance given one reaches, through `&mut`s only; with
    /// `Writes::Places`, not the allocator state of an owner the closure allocates through. An
    /// `&mut` it writes through that names no lender leads where no node says (`Led`): told where
    /// one of its captures, or the value, holds an `&mut` and leads to no storage, or this code has
    /// made such a borrow (`Ctx::unfollowed`), which the value may hold beside others.
    pub(super) fn value_writes(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (c, ty, origins): (&Option<Rc<ClosureSig>>, &Ty, &BTreeSet<usize>),
        (grain, which): (Grain, Writes),
    ) -> Led {
        let mutable = |x: &usize| self.holds_mut(ctx, flow, *x);
        let holds = match c {
            Some(c) => c.captured.iter().any(|(_, t)| self.has_mut_borrow(t)),
            None => self.has_mut_borrow(ty),
        };
        // A write through a value lands on its frontier, judged by the value's type (but for an
        // instance given an `&mut`, which no type describes); past it, `mut_reach`.
        let instance = Ty::Borrow(Mutability::Mut, Box::new(Ty::Unit), None);
        let reach = |origins: &BTreeSet<usize>| match grain {
            Grain::Atoms => ctx.reach_atoms(flow, origins),
            Grain::Nodes => flow.reach(origins),
        };
        let seen: BTreeSet<usize> = match c {
            Some(c) => {
                let own = (c.writes.contains(&CapWrite::SelfState))
                    .then_some(ctx.self_state.into_iter().chain(ctx.self_deps))
                    .into_iter()
                    .flatten();
                let written = |x: usize| {
                    c.writes.contains(&CapWrite::Local(x))
                        || (which == Writes::All && c.writes.contains(&CapWrite::Allocator(x)))
                        || (which != Writes::Lent && c.writes.contains(&CapWrite::Region(x)))
                };
                // Through an `&mut` it only reads through, it writes nothing.
                let through: BTreeSet<usize> = match c.read_only.is_disjoint(origins) {
                    true => reach(origins),
                    false => reach(&(origins - &c.read_only)),
                };
                (reach(origins).into_iter())
                    .filter(|&x| written(x) || through.contains(&x) && mutable(&x))
                    .chain(own)
                    .collect()
            }
            None if matches!(ty, Ty::Borrow(..)) && self.has_mut_borrow(ty) && *ty != instance => {
                self.frontier(ctx, flow, (Some(ty), Taken::Fresh), origins)
            }
            None if *ty == instance || self.has_mut_borrow(ty) => {
                // Storage only its shared loans lend is written through a cell it holds alone:
                // of a closure's captures, one it reads through is no part of one it writes.
                let given = |x: &usize| ctx.may_hold_only(x);
                let own = (ctx.own_loans(flow, origins).into_iter())
                    .chain(flow.reach(origins).into_iter().filter(given))
                    .collect();
                let frozen = ctx.frozen_storage(&own);
                let cell = |x: usize| {
                    ctx.stood_ty(x).is_none_or(|t| {
                        let lent = Ty::Borrow(Mutability::Shared, Box::new(t.clone()), None);
                        self.has_mut_borrow(&lent)
                    })
                };
                let by = (*ty != instance).then_some(ty);
                let mut to = self.frontier(ctx, flow, (by, Taken::Stored), origins);
                to.retain(|&x| !frozen.contains(&x) || cell(x));
                to
            }
            // A value that reaches no `&mut` but through frozen storage writes nothing: the
            // `&mut`s a shared borrow's referent holds are not written through it.
            None if matches!(ty, Ty::Borrow(Mutability::Shared, ..)) => BTreeSet::new(),
            // Nor does a value of a `copy` type parameter, which reaches no `&mut` (syntax.md's
            // `copy` bound): a `T: copy` item reaching its iterator's `&mut`-holding storage
            // writes none of it.
            None if matches!(ty, Ty::Param(_)) && self.is_copy(ty) => BTreeSet::new(),
            None => reach(origins).into_iter().filter(mutable).collect(),
        };
        let to = self.mut_reach(ctx, flow, seen);
        let rest = holds && (to.is_empty() || !ctx.unfollowed.is_empty());
        Led::new(to, rest)
    }

    /// What local `id` may write when the code holding it runs. A Δ_inst instance in handler
    /// code writes nothing that code received: the `with` that supplied it handed it beside the
    /// state's arguments (R-Loan clause 27); it stands on `*self` only as what outlives the code.
    pub(super) fn held_writes(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        id: usize,
        grain: (Grain, Writes),
    ) -> Led {
        let l = &ctx.locals[id];
        match &l.closure {
            // A cross-thread child's own writes are R-Spawn's at its spawn.
            _ if l.elsewhere => Led::default(),
            _ if ctx.delta_nodes.contains(&id) => Led::default(),
            // A callback's captures are unknown unless it is portable (which writes no capture).
            None if matches!(l.ty(), Ty::Fn(..)) && !l.portable_cb => {
                Led::new(flow.reach(&BTreeSet::from([id])), true)
            }
            None if matches!(l.ty(), Ty::Fn(..)) => Led::default(),
            c => self.value_writes(ctx, flow, (c, l.ty(), flow.origins(id)), grain),
        }
    }

    /// What a cross-thread child writes while it runs beside this code: through the `&mut`s
    /// it took (R-Spawn clause 19), by element range. A `held` task's copies of its `&mut`
    /// captures, and a callee's task's of what it was lent, are storage it holds
    /// (`Checker::hold_task`).
    pub(super) fn child_writes(&self, ctx: &Ctx, flow: &Flow, id: usize) -> Led {
        let l = &ctx.locals[id];
        // One that writes a capture itself was rejected where it was spawned; a callback's
        // captures are portable, so it writes none.
        match &l.closure {
            Some(c) if !c.writes.is_empty() => Led::default(),
            None if matches!(l.ty(), Ty::Fn(..)) => Led::default(),
            c => {
                let (o, ws) = (flow.origins(id), (Grain::Atoms, Writes::All));
                // It holds the `&mut`s it took, those it only reads through too (clause 19).
                let took = c.as_ref().filter(|c| !c.read_only.is_empty()).map(|c| {
                    Rc::new(ClosureSig {
                        read_only: BTreeSet::new(),
                        ..(**c).clone()
                    })
                });
                let c = if took.is_some() { &took } else { c };
                self.value_writes(ctx, flow, (c, l.ty(), o), ws)
            }
        }
    }
}

impl Ctx {
    /// What the storage a borrow holding `origins` points to holds borrows of: everything
    /// those origins reach behind the storage itself, the loans stored there included. An
    /// element range a call lent holds what the storage it lends from holds, never that storage
    /// or its shape, which are what the range depends on.
    pub(super) fn contents(&self, flow: &Flow, origins: &BTreeSet<usize>) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        for y in (origins.iter().copied()).filter(|&y| !self.loan_marker(y)) {
            match self.nodes.elements.get(&y) {
                Some(r) => out.extend(self.contents(flow, &r.of)),
                None => out.extend(flow.reach(flow.origins(y))),
            }
        }
        out
    }
    /// What the storage nodes `from` a walk has reached hold directly: an element range what
    /// the storage it lends from does, never that storage.
    fn held_directly(&self, flow: &Flow, from: &BTreeSet<usize>) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        let mut work: Vec<usize> = from.iter().copied().collect();
        let mut seen = BTreeSet::new();
        while let Some(x) = work.pop() {
            match self.nodes.elements.get(&x) {
                Some(r) => work.extend((r.of.iter().copied()).filter(|&o| seen.insert(o))),
                None => out.extend(flow.origins(x)),
            }
        }
        out
    }
    /// `contents`, of what a value holding `origins`, read out of storage `from`, holds behind
    /// others of them. What `from` holds is the value's own, though it depends on itself
    /// (R-Escape clause 4) or another capture may have been given a borrow of it, and so is what
    /// a captured holder does (`Checker::check_closure`).
    fn held_below(
        &self,
        flow: &Flow,
        origins: &BTreeSet<usize>,
        from: &BTreeSet<usize>,
    ) -> BTreeSet<usize> {
        let itself = |y: &usize| {
            from.contains(y) || self.locals[*y].captured && flow.origins(*y).contains(y)
        };
        if !origins.iter().any(itself) {
            return self.contents(flow, origins);
        }
        let past = |y: usize| !(origins.contains(&y) && itself(&y));
        let mut out = BTreeSet::new();
        let mut work: Vec<usize> = (origins.iter().copied())
            .filter(|&y| past(y) && !self.loan_marker(y))
            .collect();
        while let Some(y) = work.pop() {
            let held = flow.origins(y).iter().copied().filter(|&x| past(x));
            work.extend(held.filter(|&x| out.insert(x)));
        }
        out
    }
    /// Those of `own` no other was taken through, at any depth. Two taken through each other, as
    /// a loop's passes took them (`Ctx::last_pass`), both stay: either may be the last.
    pub(super) fn outermost(&self, mut own: Vec<usize>) -> Vec<usize> {
        let gone = self.gone_past(&own);
        let mut through: Vec<(usize, BTreeSet<usize>)> = Vec::new();
        own.retain(|l| {
            !gone.contains(l) || {
                let past = self.gone_past(&[*l]);
                let turns = past.contains(l);
                through.push((*l, past));
                turns
            }
        });
        let all = own.clone();
        own.retain(|l| {
            let Some((_, past)) = through.iter().find(|(x, _)| x == l) else {
                return true;
            };
            !(all.iter()).any(|o| !past.contains(o) && self.gone_past(&[*o]).contains(l))
        });
        own
    }
    /// The loans those of `own` were taken through, at every depth.
    pub(super) fn gone_past(&self, own: &[usize]) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        let mut work = own.to_vec();
        while let Some(l) = work.pop() {
            let via = self
                .nodes
                .loans
                .get(&l)
                .into_iter()
                .flat_map(|loan| &loan.via);
            work.extend(via.copied().filter(|&v| out.insert(v)));
        }
        out
    }
    /// Whether node `x` stands for a loan a pointer may hold, or not (`Loan::repoint`).
    pub(super) fn may_hold_only(&self, x: &usize) -> bool {
        (self.nodes.loans.get(x)).is_some_and(|l| l.repoint.is_some())
    }

    /// The storage place `lp` lies in, or may, what a pointer on its way may hold among it
    /// (`Loan::repoint`).
    pub(super) fn may_lie_in(&self, lp: &LoanPlace) -> BTreeSet<usize> {
        (lp.base.iter().copied())
            .chain(lp.may.values().flat_map(|s| s.base.iter().copied()))
            .collect()
    }
    /// Whether field `f` of the handler whose clause or `finally` this is holds a shared
    /// borrow and is not declared `mut`: no code re-points it (R-SharedState), so it borrows
    /// its constructor argument's referent, frozen while the instance lives: no `&mut` reached
    /// through it is written (W-Type clause 15; decision 7369).
    fn frozen_field(&self, f: &str) -> bool {
        (self.clause.as_ref())
            .and_then(|c| c.fields.iter().find(|p| p.name == f))
            .is_some_and(|p| !p.mutable && matches!(p.ty, Ty::Borrow(Mutability::Shared, ..)))
    }

    /// Whether node `x` is a holder loan (K5) or its dead generation.
    fn holder(&self, x: usize) -> bool {
        let l = self.ended_loan(x).unwrap_or(x);
        self.nodes.loans.get(&l).is_some_and(|l| l.holder)
    }

    /// Where a borrow held in this unit's handler state points when the flow names no storage
    /// it does (`lp`, its target so far, is empty): `held`, the place holding it, lies in the
    /// state's own storage (a field of `self`, a field inside one, a box's payload there:
    /// `borrow_target`), and in a clause and `finally` the state's node holds
    /// none of what its fields borrow (decision 1460). What those borrow, the constructor
    /// arguments' referents, is `*self`'s storage (`self_deps`, R-Loan clause 11), at a path no
    /// loan knows: a clause may have re-pointed one field into what another borrows. So a
    /// borrow of what the borrow points to lends there and a write through it lands there, by
    /// one resolver whatever holds it. A shared borrow in a field not declared `mut` (`frozen`,
    /// `frozen_field`) is never re-pointed: what it borrows is frozen while the instance lives
    /// (W-Type clause 15), so no write reaches it and it is no place a write could meet.
    fn state_target(&self, held: &BTreeSet<usize>, frozen: bool, lp: &mut LoanPlace) {
        if lp.base.is_empty()
            && !frozen
            && let (Some(s), Some(d)) = (self.self_state, self.self_deps)
            && held.contains(&s)
        {
            lp.base.insert(d);
            lp.path = vec![Step::Any];
        }
    }

    /// Where in storage lies what holder `h` borrows, by the loans it was taken through. `None`
    /// where one of them lends storage `t` only behind an `&mut`, or `h` reaches a node that
    /// depends on itself (R-Escape clause 4), whose store put its own node where the loans it
    /// stored were.
    pub(super) fn borrowed_spots(
        &self,
        flow: &Flow,
        (h, t): (usize, usize),
        but: &BTreeSet<usize>,
    ) -> Option<Vec<Spot>> {
        let own = |n: &usize| flow.origins(*n).contains(n);
        let mut held: Vec<Spot> = Vec::new();
        if let Some(r) = self.nodes.elements.get(&h) {
            held.extend(r.at.iter().cloned());
        } else {
            let reached = flow.reach(flow.origins(h));
            if own(&h) || reached.iter().any(own) {
                return None;
            }
            let loans: BTreeSet<usize> = (reached.iter().copied())
                .filter(|l| self.nodes.loans.contains_key(l))
                .collect();
            for l in self.lent_from(&loans) {
                if but.contains(&l) {
                    continue;
                }
                let loan = &self.nodes.loans[&l];
                if loan.behind.contains(&t) {
                    return None;
                }
                held.extend(self.spots_of((&loan.base, &loan.path), loan.may.values()));
            }
            for r in reached.iter().filter_map(|x| self.nodes.elements.get(x)) {
                held.extend(r.at.iter().cloned());
            }
        }
        Some(held)
    }

    /// The exclusive loans a value holding `origins` reaches: it writes past its own storage where
    /// they lend.
    pub(super) fn held_exclusive(&self, flow: &Flow, origins: &BTreeSet<usize>) -> BTreeSet<usize> {
        let excl = |l: &usize| self.nodes.loans.get(l).is_some_and(|l| l.excl);
        flow.reach(origins).into_iter().filter(excl).collect()
    }

    /// Where exclusive loans `of` lend, what lies behind one at no known path. A call's result taken
    /// through several of them lends below their places, and nowhere else.
    pub(super) fn lent_spots<'a>(&self, of: impl IntoIterator<Item = &'a usize>) -> Vec<Spot> {
        let of: BTreeSet<usize> = of.into_iter().copied().collect();
        let mut out = Vec::new();
        for loan in of.iter().map(|l| &self.nodes.loans[l]) {
            let several = loan.path == [Step::Any] && loan.via.len() > 1;
            if several && loan.behind.is_empty() && loan.via.is_subset(&of) {
                continue;
            }
            out.extend(self.spots_of((&loan.base, &loan.path), loan.may.values()));
            if !loan.behind.is_empty() {
                out.push(Spot {
                    base: loan.behind.clone(),
                    path: Vec::new(),
                });
            }
        }
        out
    }

    /// The loans of `own` no other of them is taken through.
    pub(super) fn top_loans<'a>(&'a self, own: &'a [usize]) -> impl Iterator<Item = usize> + 'a {
        let refined = |l: &usize| own.iter().any(|o| self.nodes.loans[o].via.contains(l));
        own.iter().copied().filter(move |l| !refined(l))
    }

    /// The one loan of `own` no other of them is taken through, if one is and its place is
    /// known: the place the value lends. A loop's pass cuts a loan of storage an earlier
    /// iteration made to no storage (`undo_pass`), which says nothing of where it points.
    /// A loop's head joins what a pointer holds without `held_past`, and leans on this: one
    /// re-pointed below itself there takes two loans (a `match`'s and its binder's, an operand's
    /// and its result's), each through the other from the second pass on, so none is on top.
    pub(super) fn direct_loan(&self, own: &[usize]) -> Option<usize> {
        let mut top = self.top_loans(own);
        match (top.next(), top.next()) {
            (Some(l), None) if !self.nodes.loans[&l].base.is_empty() => Some(l),
            _ => None,
        }
    }

    /// The loans a value holding `origins` holds itself: those not held in what it points to.
    /// A holder loan (K5) is none: it lends the place holding the handle the value points past;
    /// nor is one the pointer may hold, or not (`Loan::repoint`).
    pub(super) fn own_loans(&self, flow: &Flow, origins: &BTreeSet<usize>) -> Vec<usize> {
        self.loans_held_in(flow, origins, &BTreeSet::new())
    }

    /// `own_loans` of a value read out of storage `from`.
    fn loans_held_in(
        &self,
        flow: &Flow,
        origins: &BTreeSet<usize>,
        from: &BTreeSet<usize>,
    ) -> Vec<usize> {
        let below = self.held_below(flow, origins, from);
        (origins.iter().copied())
            .filter(|x| {
                !below.contains(x)
                    && (self.nodes.loans.get(x)).is_some_and(|l| !l.holder && l.repoint.is_none())
            })
            .collect()
    }
}
