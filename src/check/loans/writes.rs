//! What a write ends (R-Loan clause 15, *Exclusivity*): a write of a place, code a value
//! runs that writes through the `&mut`s it holds, a call's activated `&mut` operands, a
//! built-in writing through one, and an instance's clauses entered.

use super::*;
use crate::check::gates::one_mutex;

impl Checker<'_> {
    /// A write of `place` (`cause` names it) ends every loan of an overlapping place but the
    /// exclusive ones it is made through (`gone_through`).
    pub(in crate::check) fn write_ends_loans(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        place: &Expr,
        span: Span,
    ) {
        if ctx.nodes.loans.is_empty() {
            return;
        }
        if let Some(mut lp) = self.loan_place(ctx, flow, place) {
            if !flow.routes.is_empty() {
                lp.route = self.route(ctx, flow, place);
            }
            let cause = format!("the write to `{}`", print::expr(place));
            let keep = ctx.gone_through(&lp.through);
            self.end_loans(ctx, flow, &lp, &keep, (cause, span));
        }
    }

    /// A move of field `node` out of `self` (`place`), in `finally` or drop glue, ends the loans
    /// of it as a write of it does (R-Loan clauses 6, 15) [from Rust: E0505]: what borrows
    /// `self`'s state through the own capability lends the state node, which the move leaves
    /// live. A loan of the field's own node is held by what depends on that node, which the
    /// move ends (R-Escape clause 7): the move ends no such loan.
    pub(in crate::check) fn move_ends_loans(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (place, node): (&Expr, usize),
        span: Span,
    ) {
        if ctx.nodes.loans.is_empty() {
            return;
        }
        if let Some(lp) = self.loan_place(ctx, flow, place) {
            let mut keep = ctx.gone_through(&lp.through);
            keep.extend(
                (ctx.nodes.loans.iter())
                    .filter(|(_, l)| l.base.contains(&node))
                    .map(|(&l, _)| l),
            );
            let cause = format!("the move out of `{}`", print::expr(place));
            self.end_loans(ctx, flow, &lp, &keep, (cause, span));
        }
    }

    /// Code holding `own` runs here (a closure called or handed on) and writes `written`,
    /// whole: every loan of that storage ends but those in `keep` (the other operands', the
    /// handing check's), the exclusive ones its value holds, which it writes through
    /// (`gone_through`: a captured `&mut`'s, one stored behind it), and the loans `written`
    /// holds, its captures, whose uses its body judged where it was checked. None of storage
    /// its body writes directly (`direct`, a closure's captured local it assigns, a stand-in
    /// it writes through a received `&mut`) is kept, nor a shared one of storage holding an
    /// `&mut` to such storage, which that write froze (R-Loan clause 15): the write ends it
    /// as any write of the place does. Of the rest, a holder loan of a local is kept
    /// (`frontier_holders`).
    pub(in crate::check) fn run_ends_loans(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (direct, own): (&BTreeSet<usize>, &BTreeSet<usize>),
        (written, keep): (&BTreeSet<usize>, &BTreeSet<usize>),
        cause: impl FnOnce() -> String,
        span: Span,
    ) {
        if ctx.nodes.loans.is_empty() || written.is_empty() {
            return;
        }
        let held = ctx.handed_loans(flow, std::slice::from_ref(own));
        let captured = written
            .iter()
            .copied()
            .filter(|&x| ctx.locals[x].kind == LocalKind::Loan);
        let written_by = |l: &usize| {
            let loan = &ctx.nodes.loans[l];
            !loan.base.is_disjoint(direct)
                || (!loan.excl && !ctx.contents(flow, &loan.base).is_disjoint(direct))
        };
        let through = (ctx.gone_through(&held).into_iter())
            .chain(captured)
            .filter(|l| !written_by(l));
        let mut keep: BTreeSet<usize> = through.chain(keep.iter().copied()).collect();
        let (mut whole, ways) = self.ways_to(ctx, flow, (own, direct), written);
        let place = |base: BTreeSet<usize>, route: Option<Route>| LoanPlace {
            base,
            through: keep.clone(),
            may: ctx.given_whole(&keep),
            route,
            ..LoanPlace::default()
        };
        let mut places: Vec<LoanPlace> = Vec::with_capacity(ways.len() + 1);
        for (base, route) in ways {
            places.push(place(base, Some(route)));
        }
        if places.is_empty() {
            whole.clone_from(written);
        }
        if !whole.is_empty() {
            places.push(place(whole, None));
        }
        keep.extend(ctx.frontier_holders(flow, written, direct));
        let cause = cause();
        let ways = flow.routes.clone();
        for lp in places {
            self.end_loans(ctx, flow, &lp, &keep, (cause.clone(), span));
        }
        if ways.is_empty() {
            return;
        }
        // It writes through the pointers it captured, and leaves each where it leads but one it
        // assigns or lends `&mut` (`direct`).
        let pointed = |x: &usize| {
            let l = &ctx.locals[*x];
            l.kind == LocalKind::Loan
                || own.contains(x)
                    && matches!(l.kind, LocalKind::Var(_))
                    && matches!(l.ty(), Ty::Borrow(Mutability::Mut, ..))
        };
        let moved = ctx.may_lie_in(&LoanPlace {
            base: (written.iter().copied())
                .filter(|x| direct.contains(x) || !pointed(x))
                .collect(),
            may: ctx.given_whole(&keep),
            ..LoanPlace::default()
        });
        for (l, r) in ways {
            if !moved.contains(&l) && !r.is_lost(&moved) {
                flow.routes.entry(l).or_insert(r);
            }
        }
    }

    /// Code a value holding `own` runs here writes through the `&mut`s it holds (an instance's
    /// clauses, drop glue, a callee it is handed to by value): the place each of its exclusive
    /// loans lends (`exclusive_loans`, a field path kept), and of `written`, what it may write
    /// (`value_writes`), the storage no such loan lends. Every loan of those places ends but
    /// those exclusive loans and `keep` (R-Loan clause 15).
    pub(in crate::check) fn writer_ends_loans(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        held: (&BTreeSet<usize>, &BTreeSet<usize>, &BTreeSet<usize>),
        cause: impl FnOnce() -> String,
        span: Span,
    ) {
        if ctx.nodes.loans.is_empty() {
            return;
        }
        let (own, written, keep) = held;
        let excl = ctx.exclusive_loans(flow, own);
        let cause = cause();
        let end = || LoanEnd::Write(cause.clone());
        self.writer_ends_loans_as(ctx, flow, (excl, written, keep), (end, span));
    }

    /// `writer_ends_loans` through the exclusive loans `excl`, the ended loans' end made by
    /// `end`.
    pub(in crate::check) fn writer_ends_loans_as(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (excl, written, keep): (BTreeSet<usize>, &BTreeSet<usize>, &BTreeSet<usize>),
        (end, span): (impl Fn() -> LoanEnd, Span),
    ) {
        let keep: BTreeSet<usize> = keep.union(&excl).copied().collect();
        let given = ctx.given_whole(&keep);
        let place = |x: &usize| {
            let l = &ctx.nodes.loans[x];
            let mut may = given.clone();
            for (&way, s) in &l.may {
                join_spot(&mut may, way, s.clone());
            }
            LoanPlace {
                base: l.base.clone(),
                behind: l.behind.clone(),
                path: l.path.clone(),
                depth: None,
                through: keep.clone(),
                may,
                below: l.below.clone(),
                route: flow.routes.get(x).cloned(),
                lent_by: Vec::new(),
            }
        };
        let places: Vec<LoanPlace> = excl.iter().map(place).collect();
        let lent: BTreeSet<usize> = (places.iter())
            .flat_map(|p| p.base.iter().chain(p.may.values().flat_map(|s| &s.base)))
            .copied()
            .collect();
        let rest: BTreeSet<usize> = (written.iter().copied())
            .filter(|x| !lent.contains(x) && ctx.locals[*x].kind != LocalKind::Loan)
            .collect();
        for lp in places {
            self.end_loans_as(ctx, flow, &lp, &keep, (&end, span));
        }
        if !rest.is_empty() {
            let mut keep = keep.clone();
            keep.extend(ctx.frontier_holders(flow, &rest, &BTreeSet::new()));
            let lp = LoanPlace {
                base: rest,
                through: keep.clone(),
                may: given,
                ..LoanPlace::default()
            };
            self.end_loans_as(ctx, flow, &lp, &keep, (end, span));
        }
    }

    /// At a call, its `&mut` operands are activated: through each, the callee writes what its
    /// footprint `foots[i]` covers (R-Footprint; none given: everything), which ends every loan
    /// of an overlapping place but those the operand is taken through. A loan another operand
    /// holds is the handing check's (`handed`), not ended here; one only this operand's value
    /// holds (a shared reborrow `t.a = &*t.m` stored beside `t.m`) ends as a direct write's.
    pub(in crate::check) fn activate_operands(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (args, tys, foots, keeps): (&[Expr], &[Ty], &[&Footprint], &[bool]),
        per_arg: &[BTreeSet<usize>],
        callee: &str,
        span: Span,
    ) {
        if ctx.nodes.loans.is_empty() {
            return;
        }
        for (i, (a, t)) in args.iter().zip(tys).enumerate() {
            let Ty::Borrow(Mutability::Mut, pointee, _) = t else {
                continue;
            };
            let Some(target) = self.operand_target(ctx, flow, a, (t, &per_arg[i])) else {
                continue;
            };
            // A loan another operand holds is the handing check's, not ended here. At the
            // place it writes, a loan only this operand's value holds ends as a direct write's
            // would (`t.a = &*t.m; set(t.m)`); behind its `&mut`s, every loan the operands hold
            // is the handing check's.
            let others: Vec<BTreeSet<usize>> = (per_arg.iter().enumerate())
                .filter(|&(j, _)| j != i)
                .map(|(_, o)| o.clone())
                .collect();
            let handed = ctx.operand_loans(flow, &others);
            let mine = ctx.handed_loans(flow, std::slice::from_ref(&per_arg[i]));
            let handed_all: BTreeSet<usize> = mine.union(&handed).copied().collect();
            let paths: Vec<&[Step]> = match foots.get(i) {
                None | Some(Footprint::All) => vec![&[]],
                Some(Footprint::Paths(ps)) => ps.iter().map(Vec::as_slice).collect(),
            };
            let (does, then) = match ctx.call_args.get(&a.id).is_some_and(|u| u.handed_back) {
                true => ("may hand back", " to be written through"),
                false => ("writes through", ""),
            };
            // A method call `x.m(…)` writing its receiver is named as written.
            let call = match self.receivers.get(&a.id) {
                Some(r) => format!("`{}`", r.call_text(callee.trim_matches('`'))),
                None => format!("of {}", crate::syntax::call_name(span, callee)),
            };
            let cause = format!(
                "the call {call}, which {does} {}{then}",
                ctx.arg_name(a, i + 1, span)
            );
            // A callee that may change a shape behind the operand ends every borrow into its
            // elements through that shape (R-ShapeStable clause 7): their loans are left alone.
            let moves = keeps.get(i) != Some(&true);
            for p in paths {
                let (fields, elems) = match p.split_last() {
                    Some((s, pre)) if is_elements(s) => (pre, Some(s)),
                    _ => (p, None),
                };
                let mut lp = target.clone();
                lp.path.extend_from_slice(fields);
                let through = ctx.gone_through(&lp.through);
                let keep: BTreeSet<usize> = through.union(&handed).copied().collect();
                let keep_behind: BTreeSet<usize> = through.union(&handed_all).copied().collect();
                let cause = (cause.clone(), span);
                match elems {
                    None => {
                        self.end_loans(ctx, flow, &lp, &keep, cause.clone());
                        if self.leads_to_mut(pointee, p) {
                            self.write_behind(ctx, flow, &target, &keep_behind, cause.clone());
                        }
                        // A path of fields covers the element storage held below it, which no
                        // field names (R-Footprint clauses 6, 8): `{v}`, or everything through
                        // `&mut c.v`, writes `v`'s elements too.
                        if !moves
                            && !lp.path.is_empty()
                            && (self.ty_at_path(pointee, p))
                                .is_none_or(|t| self.idx.holds_elements(&t))
                        {
                            lp.path.push(Step::Elems);
                            self.end_loans(ctx, flow, &lp, &keep, cause);
                        }
                    }
                    // It lands on the elements, whose loans R-ShapeStable ends: none ends here.
                    Some(_) if moves => {
                        let all: BTreeSet<usize> = ctx.nodes.loans.keys().copied().collect();
                        lp.path.push(Step::Elems);
                        self.end_loans(ctx, flow, &lp, &all, cause);
                    }
                    // One slot of the operand's whole storage is an element range of it.
                    Some(Step::Slot(k, _))
                        if lp.path.is_empty()
                            && let Some(e) = self.slot_range(ctx, flow, args, *k, &lp) =>
                    {
                        let lp = LoanPlace {
                            base: BTreeSet::from([e]),
                            may: lp.spots().collect(),
                            through: lp.through,
                            ..LoanPlace::default()
                        };
                        self.end_loans(ctx, flow, &lp, &keep, cause);
                    }
                    Some(_) => {
                        lp.path.push(Step::Elems);
                        self.end_loans(ctx, flow, &lp, &keep, cause);
                    }
                }
            }
        }
    }

    /// Whether what a value of type `pointee` holds at footprint path `path`, or below it, may be
    /// an `&mut`. One that holds none has none on any path: most have none, and are asked once.
    fn leads_to_mut(&self, pointee: &Ty, path: &[Step]) -> bool {
        self.has_mut_borrow(pointee)
            && (self.foot_ty(pointee, path)).is_none_or(|t| self.has_mut_borrow(&t))
    }

    /// The type at footprint path `path` below `ty` (`ty_at_path`), a box's dereference being
    /// no step (R-Footprint clause 1).
    fn foot_ty(&self, ty: &Ty, path: &[Step]) -> Option<Ty> {
        let mut t = ty.clone();
        for s in path {
            while let Ty::Boxed(_, u) = t {
                t = *u;
            }
            t = self.ty_at_path(&t, std::slice::from_ref(s))?;
        }
        Some(t)
    }

    /// Whether code of footprint `foot` on a value of type `pointee` may write through an `&mut`
    /// held there: where a path it writes leads to one.
    pub(in crate::check) fn writes_past(&self, pointee: &Ty, foot: &Footprint) -> bool {
        match foot {
            Footprint::All => self.has_mut_borrow(pointee),
            Footprint::Paths(ps) => ps.iter().any(|p| self.leads_to_mut(pointee, p)),
        }
    }

    /// Code run under the lock of the mutexes `holders` hold, reached through a borrow holding
    /// `mutex`, writes through the `&mut`s their payloads hold, as a callee handed the payload
    /// `&mut` does (`writer_ends_loans`): it ends every loan of what those point to but those in
    /// `keep` and those the payloads hold, and is a write of each parameter the borrow reaches,
    /// a handle's payload being no holder here, or that reaches what it writes (R-Footprint).
    /// A shared borrow of the mutex, or of what leads to it, freezes nothing past the lock, so
    /// it lives on: what is written is reached through the mutex alone. The lock keeps that
    /// storage from code beside this that reaches it so too, and from no other (`races`).
    pub(in crate::check) fn lock_ends_loans(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (mutex, holders): (&BTreeSet<usize>, &BTreeSet<usize>),
        keep: &BTreeSet<usize>,
        cause: (String, Span),
    ) {
        let behind = self.behind_mut(ctx, flow, holders);
        ctx.note_reaches_all(&(&behind | &flow.reach(mutex)));
        if behind.is_empty() {
            return;
        }
        let held: BTreeSet<usize> = (holders.iter())
            .flat_map(|&h| ctx.held_in(flow, h).into_owned())
            .collect();
        // Not what only its shared borrows lend, which they freeze.
        let loans = ctx.handed_loans(flow, std::slice::from_ref(&held));
        let frozen = ctx.frozen_storage(&loans);
        let landed: BTreeSet<usize> = behind.difference(&frozen).copied().collect();
        let msg = || {
            "the body run under the lock writes, through what the payload holds, what a cross-thread child captures; let the mutex own the value (`mutex(v)`), which any number of tasks may lock, and take it back with `replace` in a last `with_lock`".to_string()
        };
        let by = one_mutex(ctx, holders).map(|m| BTreeSet::from([m]));
        self.write_beside(ctx, flow, (&landed, by.as_ref()), cause.1, msg);
        if ctx.nodes.loans.is_empty() {
            return;
        }
        let leads = |l: &usize| {
            (ctx.nodes.loans.get(l)).is_some_and(|loan| {
                !loan.excl
                    && loan.base.is_disjoint(&behind)
                    && !flow.reach(&loan.base).is_disjoint(holders)
            })
        };
        let keep: BTreeSet<usize> = (flow.origins.held_loans().filter(leads))
            .chain(keep.iter().copied())
            .collect();
        let behind: BTreeSet<usize> = behind.difference(&frozen).copied().collect();
        let mut excl = ctx.exclusive_loans(flow, &held);
        excl.retain(|l| !ctx.nodes.loans[l].base.is_disjoint(&behind));
        let (cause, span) = cause;
        let end = || LoanEnd::Write(cause.clone());
        self.writer_ends_loans_as(ctx, flow, (excl, &behind, &keep), (end, span));
    }

    /// Code writing below a place of `target`'s storage unseen (a callee, by its footprint)
    /// may go on through the `&mut`s held there: it writes the storage behind them
    /// (`behind_mut`) whole, ending every loan of it but those in `keep` and those the storage
    /// holds, which it goes through.
    fn write_behind(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        target: &LoanPlace,
        keep: &BTreeSet<usize>,
        cause: (String, Span),
    ) {
        let behind = self.behind_mut(ctx, flow, &target.base);
        if behind.is_empty() {
            return;
        }
        let held: BTreeSet<usize> = (target.base.iter())
            .flat_map(|&b| flow.reach(flow.origins(b)))
            .filter(|x| ctx.nodes.loans.contains_key(x))
            .collect();
        let keep: BTreeSet<usize> = keep.union(&ctx.gone_through(&held)).copied().collect();
        let through: BTreeSet<usize> = target.through.union(&held).copied().collect();
        // By the way of what the one local written there holds, if it has one.
        let mut local = target.base.iter().copied();
        let route = match (local.next(), local.next()) {
            (Some(x), None) if matches!(ctx.locals[x].kind, LocalKind::Var(_)) => {
                self.way_behind(ctx, flow, x)
            }
            _ => None,
        };
        let lp = LoanPlace {
            base: behind,
            may: ctx.given_whole(&through),
            through,
            route,
            ..LoanPlace::default()
        };
        self.end_loans(ctx, flow, &lp, &keep, cause);
    }

    /// The element range of the one slot a call writes, at the index its argument `k` holds
    /// (R-Footprint clauses 6, 8), of the place `to` its operand points to: `None` when facts
    /// name no value of it, or a later argument may change it.
    fn slot_range(
        &self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        args: &[Expr],
        k: usize,
        to: &LoanPlace,
    ) -> Option<usize> {
        if !args.iter().all(|a| self.inert(ctx, a)) {
            return None;
        }
        let at = self.affine_of(ctx, flow, args.get(k)?)?;
        let of = (to.base.iter().copied())
            .filter(|&x| ctx.locals[x].kind != LocalKind::Loan)
            .collect();
        let slot = (at, at.plus(1));
        let e = ctx.element_node(flow, (of, [].into()), slot, Ty::Unit, args[k].span);
        let starts = ctx.unplaced(&to.through);
        ctx.nodes.elements.get_mut(&e).expect("just made").starts = starts;
        Some(e)
    }

    /// What an `&mut` call operand `a`, whose value holds `origins`, writes through: where its
    /// own loan, the reservation it took when it was evaluated, lends (R-Loan clause 16:
    /// whatever its source holds by now, `f(m, { m = &mut c; 0 })` writes what `m` pointed
    /// to, decision 8080); without one, `&mut p`'s place `p`, the referent of an `&mut` held
    /// at place `a`, and for any other operand (a block, an `if`, a field of a temporary, a
    /// call's result) where its value's origins point, as for a value handed on (`lent_place`).
    /// The place answers stay for an operand whose loan does not say where the write lands
    /// (handler state no loan lends). `None` where it is storage no loan lends: region storage
    /// past a handle, which every copy of the handle reaches (R-Loan clauses 4 and 17), or what
    /// a raw pointer points to. A write there ends no loan.
    pub(in crate::check) fn operand_target(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        a: &Expr,
        (ty, origins): (&Ty, &BTreeSet<usize>),
    ) -> Option<LoanPlace> {
        let a = super::reserved_operand(a);
        if (matches!(a.kind, ExprKind::Borrow(Mutability::Mut, _)) || a.is_place())
            && let Some(&l) = ctx.nodes.loan_sites.get(&LoanAt::Borrow(a.id))
            && origins.contains(&l)
            && let Some(loan) = ctx.nodes.loans.get(&l)
            && loan.excl
            && !loan.base.is_empty()
        {
            let mut through = loan.via.clone();
            through.insert(l);
            return Some(LoanPlace {
                base: loan.base.clone(),
                behind: loan.behind.clone(),
                path: loan.path.clone(),
                depth: None,
                through,
                may: loan.may.clone(),
                below: loan.below.clone(),
                route: flow.routes.get(&l).cloned(),
                lent_by: self.lending(ctx, loan, Some(ty)),
            });
        }
        // It goes through the operand's own loan too: a copy of the `&mut` held at a place is a
        // reborrow through it (`copy_reborrow`).
        let mut lp = self.lent_place(ctx, flow, a, (ty, origins))?;
        (lp.through).extend(ctx.nodes.loan_sites.get(&LoanAt::Borrow(a.id)).copied());
        // A borrow that a call answered leads where its one loan lends, by the way that says.
        if !a.is_place()
            && !flow.routes.is_empty()
            && lp.may.is_empty()
            && let Some(l) = ctx.direct_loan(&ctx.own_loans(flow, origins))
            && ctx.nodes.loans[&l].base == lp.base
        {
            lp.route = flow.routes.get(&l).cloned();
        }
        Some(lp)
    }

    /// A built-in writes through its `&mut` operand `a`, argument `arg` (from 1), of type and
    /// origins `value` (`simd_store`, `store_le`, a device op's buffer): as `*a = …` does,
    /// every loan of the place it points to ends but those it is taken through.
    pub(in crate::check) fn write_through_operand(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (a, value, arg): (&Expr, (&Ty, &BTreeSet<usize>), usize),
        name: impl std::fmt::Display,
        span: Span,
    ) {
        if ctx.nodes.loans.is_empty() {
            return;
        }
        if let Some(lp) = self.operand_target(ctx, flow, a, value) {
            let keep = ctx.gone_through(&lp.through);
            let cause = format!("`{name}`, which writes through argument {arg}");
            self.end_loans(ctx, flow, &lp, &keep, (cause, span));
        }
    }

    /// Code of instance `id` runs here (its clauses where it is entered, `entry_check`; its
    /// `finally` and glue at its `with`'s exit, `run_finally`) and writes through the `&mut`s
    /// its state holds (`writer_ends_loans`), but for `keep` and the loans taken through those:
    /// a borrow made through the state (an op result lending what a field points to) is the
    /// receiver's, whose mode says what a use of it meets (R-Loan clauses 1 and 4). Only the
    /// state's own loans count (`own_exclusive`): not the outer ones they refine (a field
    /// `&mut *q` refines `q`'s loan), a borrow taken through `q` beside the instance being no
    /// borrow of its state; nor those held in the storage one of them lends (state holding
    /// `&mut t0` reaches the `&mut n` in `t0`), a borrow taken through `t0` beside the instance
    /// being the code's own, which the clauses' writes end (R-Loan clause 25, decision 9080).
    pub(in crate::check) fn instance_ends_loans(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (id, keep): (usize, &BTreeSet<usize>),
        cause: impl FnOnce() -> String,
        span: Span,
    ) {
        if ctx.nodes.loans.is_empty() {
            return;
        }
        let own = BTreeSet::from([id]);
        let held = flow.reach(&own);
        let mut fields: BTreeSet<usize> = ctx.own_exclusive(flow, &held).into_iter().collect();
        // One ended since still tells which it refines.
        let ended = held.iter().filter_map(|g| ctx.nodes.loan_gens.get(g));
        let outer: BTreeSet<usize> = (fields.iter().chain(ended))
            .flat_map(|l| ctx.nodes.loans[l].via.iter().copied())
            .collect();
        fields.retain(|l| !outer.contains(l));
        let mut keep = keep.clone();
        keep.extend(
            (ctx.nodes.loans.iter())
                .filter(|(_, l)| !l.via.is_disjoint(&fields))
                .map(|(&l, _)| l),
        );
        let written = (self.held_writes(ctx, flow, id, (Grain::Atoms, Writes::Places))).named();
        let own = (&own, &written, &keep);
        self.writer_ends_loans(ctx, flow, own, cause, span);
    }
}
