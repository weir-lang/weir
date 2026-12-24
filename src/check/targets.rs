//! Loan targets: what place a borrow or a write lands on (`loan_place`, `borrow_target`,
//! `frontier`), what an `&mut` a value holds reaches (`mut_reach`, `holds_mut`), and what a value
//! may write (`value_writes`, `held_writes`). Storage judgements below the facts and the loans that
//! read them.

use super::*;
use loanstate::{LoanPlace, Repoint, Spot, Way, join_spot};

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
                let held: BTreeSet<usize> = (ctx.may_lie_in(&lp).iter())
                    .flat_map(|&x| flow.reach(flow.origins(x)))
                    .collect();
                Some(self.target_of(ctx, flow, (&held, false, None), lp.through))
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
        (origins, mutable, point): (&BTreeSet<usize>, bool, Option<&Ty>),
        mut through: BTreeSet<usize>,
    ) -> LoanPlace {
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
        let own = ctx.own_loans(flow, origins);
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
        let (held, taken): (BTreeSet<usize>, BTreeSet<usize>) =
            (flow.reach(origins).into_iter().filter(excl)).partition(given);
        through.extend(taken);
        let fits = |s: &Spot| {
            (s.base.iter()).any(|&b| match (point, ctx.stood_ty(b)) {
                (Some(t), Some(ty)) => {
                    (self.ty_at_path(ty, &s.path)).is_none_or(|ty| self.idx.may_write_into(t, &ty))
                }
                _ => true,
            })
        };
        let mut may: BTreeMap<Way, Spot> = BTreeMap::new();
        if !held.is_empty() {
            let mut direct: BTreeSet<usize> = origins.intersection(&held).copied().collect();
            if point.is_none() {
                direct = &direct - &ctx.held_below(flow, origins);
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
        // Of an `&mut`, only its exclusive own loans: no `&mut` points into storage only shared
        // loans lend (W-Type clause 15; decision 7351).
        let own: Vec<usize> = match mutable {
            true => own.into_iter().filter(excl).collect(),
            false => own,
        };
        let lies_in = |l: &usize| {
            let loan = &ctx.nodes.loans[l];
            let mut places = loan.base.difference(&loan.behind).peekable();
            places.peek().is_none()
                || places.any(|&x| match (point, ctx.storage_ty(x)) {
                    (Some(t), Some(s)) => self.idx.may_write_into(t, s),
                    _ => true,
                })
        };
        let read_from = own.iter().any(|l| !lies_in(l));
        let own: Vec<usize> = own.into_iter().filter(lies_in).collect();
        let storage = match read_from {
            true => (self.frontier(ctx, flow, point, origins).into_iter())
                .filter(|&y| !ctx.loan_marker(y))
                .collect(),
            false => self.direct_storage(ctx, flow, origins),
        };
        // Storage no loan lends: an `&mut` parameter's referent, a clause's frame, and a
        // handler's state, which an op result borrows without a loan of its own (decision 3893).
        let loanless = |x: &usize| {
            matches!(
                ctx.locals[*x].kind,
                LocalKind::Referent | LocalKind::Frame | LocalKind::State
            )
        };
        if let Some(l) = ctx.direct_loan(&own)
            && (storage.iter()).all(|x| !loanless(x) || ctx.nodes.loans[&l].base.contains(x))
        {
            let loan = &ctx.nodes.loans[&l];
            through.extend(loan.via.iter().copied().filter(excl));
            return LoanPlace {
                base: loan.base.clone(),
                behind: loan.behind.clone(),
                depth: Some(loan.path.len()),
                path: loan.path.clone(),
                through,
                may,
            };
        }
        let is_loan = |x: usize| ctx.loan_marker(x);
        // What a capture may have been given is a place of its own (`ended_by`), where no loan
        // of the value lends that storage too.
        let mut storage = storage;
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
        }
    }

    /// What a value holding `origins` may point at directly, its frontier, kept apart from what
    /// it reaches (decision 1141). Its own loans (those held behind no other origin) point at
    /// their places, not at their `behind` storage, and what lies behind those it reaches; what
    /// a live shared loan held behind an origin lends whole no live `&mut` points at (R-Loan,
    /// W-Type clause 15), but for one taken through an exclusive loan (`&*m`); a loan held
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
    pub(super) fn frontier(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        ty: Option<&Ty>,
        origins: &BTreeSet<usize>,
    ) -> BTreeSet<usize> {
        self.frontier_by(ctx, flow, ty, origins, Ctx::storage_ty)
    }

    /// `frontier` with a node's type read by `node_ty`.
    fn frontier_by(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        ty: Option<&Ty>,
        origins: &BTreeSet<usize>,
        node_ty: fn(&Ctx, usize) -> Option<&Ty>,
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
            .collect();
        let own: BTreeSet<usize> = (origins.iter().copied())
            .filter(|l| !behind.contains(l))
            .filter_map(|l| {
                (ctx.nodes.loans.get(&l)).filter(|loan| !loan.holder && loan.repoint.is_none())
            })
            .flat_map(|loan| loan.base.difference(&loan.behind).copied())
            .collect();
        // An element range a call lent is storage of the elements' type (`lend_elements`).
        let typed = |x: usize| {
            node_ty(ctx, x).or_else(|| {
                (ctx.is_element(x))
                    .then(|| ctx.locals[x].ty())
                    .filter(|t| **t != Ty::Unit)
            })
        };
        let points = |x: usize| match (ty, typed(x)) {
            (Some(t), Some(s)) => self.idx.may_write_into(t, s),
            (Some(t), None) => self.has_mut_borrow(t),
            (None, _) => true,
        };
        let under: BTreeSet<usize> = (own.iter().copied())
            .filter(|&b| points(b))
            .flat_map(|b| flow.reach(flow.origins(b)))
            .collect();
        // A capability's state with holder positions stands for storage its ops hand out
        // (R-Store clause 15): an op result may point into it directly beside a borrow
        // parameter's place, whose storage the same perform may have made reach it.
        let lent_state =
            |x: usize| ctx.locals[x].kind == LocalKind::State && self.state_holds(ctx, x);
        (origins.iter().copied())
            .filter(|&x| !lent.contains(&x) && !(behind.contains(&x) && ctx.loan_marker(x)))
            .filter(|&x| (own.contains(&x) || !under.contains(&x) || lent_state(x)) && points(x))
            .filter(|&x| ctx.locals[x].kind != LocalKind::Instance)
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
        (self.frontier(ctx, flow, None, origins).into_iter())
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
        let behind = |x: usize| {
            let inner = (ctx.nodes.elements.get(&x)).map(|r| ctx.contents(flow, &r.of));
            match inner {
                Some(c) if !c.is_empty() => c,
                _ => flow.reach(flow.origins(x)),
            }
        };
        // A field of `self` no local holds points into `*self` (below), never wherever `self`'s
        // storage reaches: one not declared `mut` is never re-pointed.
        let origins = match ctx.var_local(b) {
            Some(id) => flow.origins(id).clone(),
            None if walk::self_field(b).is_some() => BTreeSet::new(),
            None => (ctx.may_lie_in(&held).iter())
                .flat_map(|&x| behind(x))
                .collect(),
        };
        let mutable = (self.pure_place(ctx, b))
            .is_some_and(|p| matches!(*p.ty, Ty::Borrow(Mutability::Mut, ..)));
        let frozen = walk::self_field(b).is_some_and(|f| ctx.frozen_field(f));
        let LoanPlace { base, through, .. } = held;
        // An `&mut` read out of the place (`u = *e`) is judged by its type (`target_of`); a shared
        // borrow keeps every own loan, as a handle's storage past it lends none (W-Type clause 15).
        let point = (self.pure_place(ctx, b)).and_then(|p| match &*p.ty {
            Ty::Borrow(Mutability::Mut, pointee, _) => {
                Some(Ty::Borrow(Mutability::Mut, pointee.clone(), None))
            }
            _ => None,
        });
        let mut lp = self.target_of(ctx, flow, (&origins, mutable, point.as_ref()), through);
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
    /// code handed a value (`value_writes`). With `Grain::Atoms` an element range is not walked
    /// past: it stands for its elements alone (R-Disjoint).
    pub(super) fn mut_reach(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        mut seen: BTreeSet<usize>,
        grain: Grain,
    ) -> BTreeSet<usize> {
        let mutable = |x: usize| self.holds_mut(ctx, flow, x);
        let mut work: Vec<usize> = seen.iter().copied().filter(|&x| mutable(x)).collect();
        while let Some(o) = work.pop() {
            if grain == Grain::Atoms && ctx.is_element(o) {
                continue;
            }
            // A node depending on itself (R-Escape clause 4) holds no storage through that mark:
            // what its origins reach is not behind its own `&mut`s.
            let mut held = ctx.held_in(flow, o);
            if held.contains(&o) {
                held.to_mut().remove(&o);
            }
            // A stand-in is written through by its own type, not that of the borrow to it: a
            // `*m` of shared borrows holds no writer (A-loan-shared-behind-param).
            for x in self.frontier_by(ctx, flow, ctx.stood_ty(o), &held, Ctx::stood_ty) {
                if seen.insert(x) && mutable(x) {
                    work.push(x);
                }
            }
        }
        seen
    }

    /// `holders` and the storage a store into them may land in past them. Where every holder's
    /// type is plain through shared borrows (`plain_through_shared`), no borrow it holds
    /// reaches storage written through an `&`, and a store lands where a write through it
    /// would: each holder's frontier (R-Store clause 9) of what it holds (`held_in`), judged by
    /// the holder's storage type, followed on from there, never past a shared borrow, whose
    /// referent is frozen (W-Type clause 15). Anywhere else, or with a holder no type says,
    /// everything the holders reach (a weak update; decision 12629). A mutex's holder node is
    /// written only under its lock, which judges that store (R-Store clause 2): no store through
    /// a place or a call's `&mut` lands there.
    pub(super) fn store_reach(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        holders: &BTreeSet<usize>,
    ) -> BTreeSet<usize> {
        // A capability's state stands for what its ops lend, which its clauses reach past only
        // through what that state holds (`frontier`), never through its instance.
        let plain = |h: &usize| {
            ctx.locals[*h].kind == LocalKind::State
                || (ctx.storage_ty(*h)).is_some_and(|t| self.idx.plain_through_shared(t))
        };
        let mut seen = holders.clone();
        if holders.iter().all(plain) {
            let mut work: Vec<usize> = seen.iter().copied().collect();
            while let Some(o) = work.pop() {
                let held = ctx.held_in(flow, o);
                // A known instance's state lends what its fields borrow (`op_deps`).
                let held = match ctx.locals[o].kind {
                    LocalKind::State if self.state_holds(ctx, o) => std::borrow::Cow::Owned(
                        (held.iter().copied())
                            .flat_map(|x| match ctx.locals[x].kind {
                                LocalKind::Instance => flow.origins(x).clone(),
                                _ => BTreeSet::from([x]),
                            })
                            .collect(),
                    ),
                    _ => held,
                };
                for x in self.frontier(ctx, flow, ctx.storage_ty(o), &held) {
                    if seen.insert(x) {
                        work.push(x);
                    }
                }
            }
        } else {
            seen = flow.reach(holders);
        }
        seen.retain(|x| ctx.locals[*x].kind != LocalKind::Holder);
        seen
    }

    /// What a value may write when the code it is handed to runs: a closure's written and `&mut`
    /// captures, what an `&mut` or an instance given one reaches, through `&mut`s only; with
    /// `Writes::Places`, not the allocator state of an owner the closure allocates through.
    pub(super) fn value_writes(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (c, ty, origins): (&Option<Rc<ClosureSig>>, &Ty, &BTreeSet<usize>),
        (grain, which): (Grain, Writes),
    ) -> BTreeSet<usize> {
        let mutable = |x: &usize| self.holds_mut(ctx, flow, *x);
        // A write through a value lands on its frontier, judged by the value's type (but for an
        // instance given an `&mut`, which no type describes); past it, `mut_reach`.
        let instance = Ty::Borrow(Mutability::Mut, Box::new(Ty::Unit), None);
        let reach = match grain {
            Grain::Atoms => ctx.reach_atoms(flow, origins),
            Grain::Nodes => flow.reach(origins),
        };
        let reach = reach.into_iter();
        let seen: BTreeSet<usize> = match c {
            Some(c) => {
                let own = (c.writes.contains(&CapWrite::SelfState))
                    .then_some(ctx.self_state.into_iter().chain(ctx.self_deps))
                    .into_iter()
                    .flatten();
                let written = |x: usize| {
                    c.writes.contains(&CapWrite::Local(x))
                        || (which == Writes::All && c.writes.contains(&CapWrite::Allocator(x)))
                };
                (reach.filter(|&x| written(x) || mutable(&x)))
                    .chain(own)
                    .collect()
            }
            None if *ty == instance => {
                // Storage only its shared loans lend is written through a cell it holds alone.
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
                let mut to = self.frontier(ctx, flow, None, origins);
                to.retain(|&x| !frozen.contains(&x) || cell(x));
                to
            }
            None if self.has_mut_borrow(ty) => {
                self.frontier_by(ctx, flow, Some(ty), origins, Ctx::stood_ty)
            }
            // A value that reaches no `&mut` but through frozen storage writes nothing: the
            // `&mut`s a shared borrow's referent holds are not written through it.
            None if matches!(ty, Ty::Borrow(Mutability::Shared, ..)) => BTreeSet::new(),
            // Nor does a value of a `copy` type parameter, which reaches no `&mut` (syntax.md's
            // `copy` bound): a `T: copy` item reaching its iterator's `&mut`-holding storage
            // writes none of it.
            None if matches!(ty, Ty::Param(_)) && self.is_copy(ty) => BTreeSet::new(),
            None => reach.filter(mutable).collect(),
        };
        self.mut_reach(ctx, flow, seen, grain)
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
    ) -> BTreeSet<usize> {
        let l = &ctx.locals[id];
        match &l.closure {
            // A cross-thread child's own writes are R-Spawn's at its spawn.
            _ if l.elsewhere => BTreeSet::new(),
            _ if ctx.delta_nodes.contains(&id) => BTreeSet::new(),
            // A callback's captures are unknown unless it is portable (which writes no capture).
            None if matches!(l.ty(), Ty::Fn(..)) && !l.portable_cb => {
                flow.reach(&BTreeSet::from([id]))
            }
            None if matches!(l.ty(), Ty::Fn(..)) => BTreeSet::new(),
            c => self.value_writes(ctx, flow, (c, l.ty(), flow.origins(id)), grain),
        }
    }

    /// What a cross-thread child writes while it runs beside this code: through the `&mut`s
    /// it took (R-Spawn clause 19), by element range. A `held` task's copies of its `&mut`
    /// captures, and a callee's task's of what it was lent, are storage it holds
    /// (`Checker::hold_task`).
    pub(super) fn child_writes(&self, ctx: &Ctx, flow: &Flow, id: usize) -> BTreeSet<usize> {
        let l = &ctx.locals[id];
        // One that writes a capture itself was rejected where it was spawned; a callback's
        // captures are portable, so it writes none.
        match &l.closure {
            Some(c) if !c.writes.is_empty() => BTreeSet::new(),
            None if matches!(l.ty(), Ty::Fn(..)) => BTreeSet::new(),
            c => {
                let (o, ws) = (flow.origins(id), (Grain::Atoms, Writes::All));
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
    /// `contents`, of what a value holding `origins` holds behind others of them. A captured
    /// holder depends on itself (`Checker::check_closure`): what it holds is its own, not held
    /// behind it.
    pub(super) fn held_below(&self, flow: &Flow, origins: &BTreeSet<usize>) -> BTreeSet<usize> {
        let itself = |y: &usize| self.locals[*y].captured && flow.origins(*y).contains(y);
        match origins.iter().any(itself) {
            true => {
                let others = (origins.iter().copied()).filter(|y| !itself(y)).collect();
                self.contents(flow, &others)
            }
            false => self.contents(flow, origins),
        }
    }
    /// Whether node `x` stands for a loan a pointer may hold, or not (`Loan::repoint`).
    pub(super) fn may_hold_only(&self, x: &usize) -> bool {
        (self.nodes.loans.get(x)).is_some_and(|l| l.repoint.is_some())
    }

    /// The storage place `lp` lies in, or may, what a pointer on its way may hold among it
    /// (`Loan::repoint`).
    fn may_lie_in(&self, lp: &LoanPlace) -> BTreeSet<usize> {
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
        let below = self.held_below(flow, origins);
        (origins.iter().copied())
            .filter(|&x| {
                self.loan_marker(x)
                    && !below.contains(&x)
                    && self
                        .nodes
                        .loans
                        .get(&x)
                        .is_some_and(|l| !l.holder && l.repoint.is_none())
            })
            .collect()
    }
}
