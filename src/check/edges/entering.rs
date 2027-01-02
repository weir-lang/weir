//! R-Loan at a use that may enter an instance (clauses 1–8, 12): the borrows it meets
//! (`Borrower`), the clause's own instance (`own_entry`), the instances a use enters
//! (`entry_check`), and unseen backings and their stand-ins.

use super::*;

impl<'p> Checker<'p> {
    /// The borrows a use that may enter an instance meets: live locals and pending values, what
    /// the unit stored into storage that outlives it, and the values handed to it (`args`).
    /// Which state nodes each borrows is `Borrower::of`'s (R-Loan).
    fn borrowers(&self, ctx: &Ctx, flow: &Flow, args: &[BTreeSet<usize>]) -> Vec<Borrower> {
        let live = self.live(ctx, flow);
        let mut out: Vec<Borrower> = (live.iter())
            .map(|&id| {
                let l = &ctx.locals[id];
                let (c, o) = (&l.closure, flow.origins(id));
                Borrower {
                    holder: Some(id),
                    ..self.borrower_excl(ctx, flow, (c, l.ty(), o), self.local_has_mut_borrow(l))
                }
            })
            .collect();
        // A `with` instance holds what its fields borrow until the `with` ends, whatever its
        // clauses read later (R-Loan clause 16).
        let withs = (ctx.with_scopes.iter())
            .filter_map(|&d| ctx.scopes.get(d - 1))
            .flatten()
            .filter_map(|(_, b)| match b {
                Binding::Cap(c) => c.node.filter(|&n| flow.get(n)),
                _ => None,
            });
        for id in withs {
            let l = &ctx.locals[id];
            let o = flow.origins(id);
            out.push(Borrower {
                holder: Some(id),
                ..self.borrower_excl(ctx, flow, (&None, l.ty(), o), self.local_has_mut_borrow(l))
            });
        }
        // A position of the unit's seam and a closure's capture outlive the unit: what it
        // stored into them is held after it returns, whatever its own code uses later.
        let mut kept: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        let live_set: crate::fxhash::FxSet<usize> = live.iter().copied().collect();
        for &(h, o) in flow.stores.keys() {
            let l = &ctx.locals[h];
            if (ctx.seam_position(h) || l.captured) && !live_set.contains(&h) {
                kept.entry(h).or_default().insert(o);
            }
        }
        out.extend(kept.into_iter().map(|(h, os)| {
            let l = &ctx.locals[h];
            let ty = match (&l.kind, l.ty()) {
                (LocalKind::Referent, Ty::Borrow(_, t, _)) => &**t,
                (_, t) => t,
            };
            Borrower {
                reach: flow.reach(&os),
                holder: Some(h),
                excl: self.has_mut_borrow(ty),
                writes: BTreeSet::new(),
            }
        }));
        out.extend(Borrower::untyped(flow, args));
        out
    }

    /// Whether a borrow `borrowers` lists may reach one of `states`: what the live locals, the
    /// `with` instances, what the unit stored into a parameter's referent or a capture, and
    /// `args` reach, walked once. No borrower borrows a state no live borrow reaches, so a
    /// point where none does meets none.
    fn may_borrow_state(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        args: &[BTreeSet<usize>],
        states: &[usize],
    ) -> bool {
        let mut work: Vec<usize> = Vec::new();
        for id in self.live(ctx, flow) {
            work.extend(flow.origins(id));
        }
        for (_, b) in (ctx.with_scopes.iter())
            .filter_map(|&d| ctx.scopes.get(d - 1))
            .flatten()
        {
            if let Binding::Cap(c) = b
                && let Some(n) = c.node
            {
                work.extend(flow.origins(n));
            }
        }
        for &(h, o) in flow.stores.keys() {
            if ctx.seam_position(h) || ctx.locals[h].captured {
                work.push(o);
            }
        }
        work.extend(args.iter().flatten());
        let mut seen = crate::fxhash::FxSet::default();
        while let Some(x) = work.pop() {
            if seen.insert(x) {
                if states.contains(&x) {
                    return true;
                }
                work.extend(flow.origins(x));
            }
        }
        false
    }

    /// A value of type `ty` (a closure `c`) reaching `origins`, handed to code a point runs:
    /// exclusive where it is an `&mut`, else writing what a closure's body writes.
    pub(in crate::check) fn borrower(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (c, ty, origins): (&Option<Rc<ClosureSig>>, &Ty, &BTreeSet<usize>),
    ) -> Borrower {
        self.borrower_excl(ctx, flow, (c, ty, origins), self.has_mut_borrow(ty))
    }

    /// `borrower`, with whether `ty` has an `&mut` (`has_mut_borrow`) asked already.
    fn borrower_excl(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (c, ty, origins): (&Option<Rc<ClosureSig>>, &Ty, &BTreeSet<usize>),
        excl: bool,
    ) -> Borrower {
        let writes = match c {
            Some(_) => {
                let ws = (Grain::Nodes, Writes::Places);
                self.value_writes(ctx, flow, (c, ty, origins), ws).named()
            }
            None => BTreeSet::new(),
        };
        Borrower {
            reach: flow.reach(origins),
            holder: None,
            excl,
            writes,
        }
    }

    /// Arguments handed to code a point runs (`closures`, of types `tys`, reaching `origins`),
    /// each judged by its type (`borrower`).
    pub(in crate::check) fn typed(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        closures: &[Option<Rc<ClosureSig>>],
        tys: &[Ty],
        origins: &[BTreeSet<usize>],
    ) -> Vec<Borrower> {
        (closures.iter().zip(tys).zip(origins))
            .map(|((c, t), o)| self.borrower(ctx, flow, (c, t, o)))
            .collect()
    }

    /// R-Loan for the clause's own instance at a point where `who` runs, code that may enter it
    /// in the receiver's mode (clause 5). The clause holds the state in that mode until it
    /// returns and lends the hold only to the body. Under an exclusive receiver the hold meets
    /// other tasks by itself; otherwise a borrow of `self` live after the point, or handed to its
    /// code, conflicts in the receiver's mode.
    pub(in crate::check) fn own_entry(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        handed: &[Borrower],
        who: Entrant,
        span: Span,
        what: &str,
    ) {
        let Some(cl) = &ctx.clause else { return };
        let (what, blame) = match (who, cl.recv) {
            (Entrant::Body, _) => (what.to_string(), Vec::new()),
            (Entrant::Tasks(here), Recv::Excl) => {
                // An allocator's suspension is R-AllocNoSuspend's.
                if !cl.allocator {
                    let outer = here.susp_why(|t| t < cl.base);
                    let msg = format!(
                        "{what} takes an S edge from an outer capability while this exclusive clause holds its state"
                    );
                    let d = self.err_blamed(Rule::Loan, span, msg, Vec::new(), vec![outer]);
                    self.mark_shared_clears(ctx, flow, handed, d);
                }
                return;
            }
            (Entrant::Sched(_), Recv::Excl) => return,
            (Entrant::Tasks(here) | Entrant::Sched(here), Recv::Shared) => {
                if !here.susp.is_empty() {
                    (format!("{what}'s S edge"), vec![here.susp_why(|_| true)])
                } else {
                    // A callback's code is unknown: nothing narrows its scheduling point.
                    let why = match here.sched {
                        true => here.sched_why(),
                        false => fixed(),
                    };
                    (format!("a scheduling point inside {what}"), vec![why])
                }
            }
        };
        let Some(s) = ctx.self_state else { return };
        let met = self
            .borrowers(ctx, flow, &[])
            .into_iter()
            .chain(handed.iter().cloned());
        for b in met {
            if b.of(s).is_some_and(|excl| cl.recv == Recv::Excl || excl) {
                let msg = format!(
                    "{} borrows `self`'s state across {what}, which lends it to code that may enter this instance",
                    b.who(ctx)
                );
                self.err_blamed(Rule::Loan, span, msg, Vec::new(), blame.clone());
            }
        }
    }

    /// R-Loan at a use that may run clauses: a perform, a call, a closure call, a `destroy`, a
    /// `with`'s `finally`. The clauses of each instance it may enter run here, on what its
    /// fields borrow here, which joins the instance node's origins (R-Escape, Instances), and
    /// write through the `&mut`s its state holds (`instance_ends_loans`). `here.enters` are the
    /// instances it may enter, through Δ_inst. A borrow of one's state (a loan, from an op
    /// result; in `finally`, of `self` when the own capability is entered) may not be live
    /// across the use nor among `args`, what it is handed; a borrow of a capability's state node
    /// is a loan of an instance `node_lent` names. In `finally`, code entering the own
    /// capability's clauses reads and writes `self` there (`own_entered`). Returns what only the
    /// caller can check: loans, by instance, met by the entry of another instance or a callback
    /// (`Loans`), of which a summary keeps those on capability parameters.
    pub(in crate::check) fn entry_check(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        here: &Eff,
        args: &[BTreeSet<usize>],
        block_end: bool,
        (span, what): (Span, &str),
    ) -> Loans {
        // Entering an instance runs the backings it holds (`Eff::backs`, from `CapInfo::backs`):
        // a region capability's owner's, and those of owners a handler's state holds, which are
        // not its Δ_inst (decision 708). A backing this code cannot see is a stand-in
        // (`NodeFacts::unseen`), met apart below.
        let at = here;
        let entered: VecSet<usize> = (at.enters.iter().chain(&at.backs).copied())
            .filter(|&u| !ctx.is_stand_in(u))
            .collect();
        let unseen = self.stand_ins(ctx, &at.backs, true);
        let handed = (unseen.iter().flatten()).any(|&n| self.owner_handed(ctx, n));
        self.entered_beside_tasks(ctx, flow, &entered, (&at.calls, handed));
        // The clauses write through the `&mut`s each state holds: every loan of what those point
        // to ends here but theirs and those handed to the use, which the handing check meets
        // (R-Loan clause 15). A block's value is held past its end, not handed.
        if !ctx.nodes.loans.is_empty() {
            let nodes: Vec<usize> = (ctx.scope_caps())
                .filter_map(|(_, c)| c.node.filter(|_| entered.contains(&c.uid)))
                .collect();
            let keep = match block_end {
                true => BTreeSet::new(),
                false => ctx.operand_loans(flow, args),
            };
            for node in nodes {
                let name = ctx.locals[node].label();
                let cause =
                    || format!("entering `{name}`, whose clauses write it through its state");
                self.instance_ends_loans(ctx, flow, (node, &keep), cause, span);
            }
        }
        if !block_end
            && !here.backs.is_empty()
            && let Some(at) = self.at
        {
            self.visit(Edge::Backing { at: Point::At(at) });
        }
        // The clauses may keep what the fields borrow here (a borrow held across `resume`, an
        // op result), so the instance depends on it from now on, like any value's origins.
        let caps: Vec<_> = ctx.scope_caps().collect();
        for (_, c) in &caps {
            let Some(node) = c.node.filter(|_| entered.contains(&c.uid)) else {
                continue;
            };
            let mut lent = flow.reach(flow.origins(node));
            lent.remove(&node);
            flow.add_origins(&ctx.locals, node, lent);
        }
        let mut out = Loans::default();
        // What borrows here, found once the first state is met, with the borrowers reaching
        // each node, in order: a point meets every capability in scope. A point where no live
        // borrow reaches a state meets none (`may_borrow_state`).
        let stated: Vec<(&str, &CapInfo, usize)> = (caps.iter())
            .filter_map(|&(n, c)| {
                // In `finally`, the own capability's clauses use `self`.
                let own = ctx.self_state.filter(|_| ctx.own_cap == Some(c.uid));
                Some((n, c, c.state.or(own)?))
            })
            .collect();
        let states: Vec<usize> = stated.iter().map(|&(_, _, s)| s).collect();
        let met = !states.is_empty() && self.may_borrow_state(ctx, flow, args, &states);
        debug_assert!(
            met || (self.borrowers(ctx, flow, args).iter())
                .all(|b| states.iter().all(|s| !b.reach.contains(s))),
            "a borrow reaches a state `may_borrow_state` missed"
        );
        let mut borrowers = None;
        for &(n, c, s) in stated.iter().filter(|_| met) {
            let (borrowers, by_node) = borrowers.get_or_insert_with(|| {
                let bs = self.borrowers(ctx, flow, args);
                let mut by_node: FxMap<usize, Vec<usize>> = FxMap::default();
                for (i, b) in bs.iter().enumerate() {
                    for &x in &b.reach {
                        by_node.entry(x).or_default().push(i);
                    }
                }
                (bs, by_node)
            });
            let bad: Vec<(&Borrower, bool)> = (by_node.get(&s).into_iter().flatten())
                .map(|&i| &borrowers[i])
                .filter_map(|b| Some((b, b.of(s)?)))
                .collect();
            if bad.is_empty() {
                continue;
            }
            let mut lent = CapInfo::node_lent(c);
            if self.lends_no_state(c) {
                lent.remove(&c.uid);
            }
            let hit = hits(&lent, &entered);
            if !hit.is_empty() {
                let whose = if hit.contains_key(&c.uid) {
                    format!("`{n}`")
                } else {
                    format!("an instance `{n}` was given")
                };
                for (b, e) in &bad {
                    let why = format!(
                        "{} borrows the state of {whose}, which this use may enter a clause of while the borrow is held",
                        b.who(ctx)
                    );
                    let owned =
                        (b.holder).and_then(|h| self.node_owned_path(ctx, flow, h, |x| x == s));
                    let hold = Hold::new(LoanOf::Lent, *e);
                    self.report_loan(&hit, hold, span, (why, Vec::new()), owned);
                }
            }
            // A clause's callbacks are op arguments, handed by a perform that cannot see this
            // loan: one may enter an instance from outside the clause while it is held
            // (R-Envelope clause 11).
            if !at.calls.is_empty() && !ctx.has_caller() && ctx.outside(c) {
                for (b, e) in &bad {
                    let why = format!(
                        "{} borrows the state of `{n}`, which a callback argument called here, unseen by the perform that hands it, may enter while the borrow is held",
                        b.who(ctx)
                    );
                    let hold = Hold::new(LoanOf::Lent, *e);
                    self.report_loan(&lent, hold, span, (why, Vec::new()), None);
                }
            }
            let excl = bad.iter().any(|(_, e)| *e);
            // By instance: a `with`'s clause check sees a capability parameter of the code
            // around it only through a Δ_inst's `reach` (`export_loans` keeps parameters).
            let hold = Hold::new(LoanOf::Lent, excl);
            for u in conflicting(&lent, hold) {
                for &b in entered.iter().filter(|&&b| b != u) {
                    out.caps.insert((u, b, hold));
                }
                for g in at.calls.iter().filter(|g| !ctx.clause_param(g)) {
                    out.calls.insert((u, LoanSite::Callback(g.clone()), hold));
                }
            }
        }
        // An unseen backing that code this point runs carries (a closure, an instance holding
        // the owner or its region capability) runs here too, and meets the
        // borrows live here or handed to that code (R-Unseen clause 1); the point that uses the
        // owner itself met it already (`backing_entry`, `region_cap`).
        for reached in &unseen {
            self.unseen_meet(ctx, reached, |me| me.borrowers(ctx, flow, args), span);
        }
        let entered_here: VecSet<usize> = here.enters.iter().chain(&here.backs).copied().collect();
        // In `finally`, this code enters the own capability's clauses as it starts, before its
        // abort paths (decision 844), however it reaches them: a perform or a call given the
        // capability, glue it is supplied to, a release whose block it frees, an owner's
        // backing.
        if !block_end {
            self.own_entered(ctx, flow, &entered_here, (span, what));
        }
        out
    }

    /// Code entering the backing of an owner it was handed and cannot see (R-Owner clause 8,
    /// R-Unseen clause 1), the owner's value reaching `reached`, where it uses the owner: each
    /// borrow live here, or `handed` to the code running the backing (a call's arguments,
    /// typed), meets it (`unseen_meet`).
    pub(in crate::check) fn unseen_backing(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (reached, handed): (&BTreeSet<usize>, ArgParts),
        span: Span,
    ) {
        let met = |me: &Self| {
            let mut b = me.borrowers(ctx, flow, &[]);
            b.extend(me.typed(ctx, flow, handed.0, handed.1, handed.2));
            b
        };
        self.unseen_meet(ctx, reached, met, span);
    }

    /// The stand-in instance (`NodeFacts::unseen`) for the unseen backing of the owners a value
    /// reaching `reached` is, holds or borrows: one per node set in this code, so a loop's
    /// passes and a closure's checks name the same one. `met`: this point's own check met it.
    pub(in crate::check) fn stand_in(
        &mut self,
        ctx: &Ctx,
        reached: BTreeSet<usize>,
        met: bool,
    ) -> usize {
        let found = ctx.nodes.unseen.borrow().find(&reached);
        let u = found.unwrap_or_else(|| {
            let u = self.uid();
            let s = StandIn {
                nodes: reached,
                met: BTreeSet::new(),
            };
            ctx.nodes.unseen.borrow_mut().insert(u, s);
            u
        });
        if met && let Some(m) = ctx.nodes.unseen.borrow_mut().met_mut(u) {
            m.insert(self.at);
        }
        u
    }

    /// What each stand-in among `backs` reaches here (`NodeFacts::unseen`), of the nodes still
    /// declared (a loop pass drops its own); `here`: only those this point's own check did not
    /// meet.
    pub(in crate::check) fn stand_ins<'a>(
        &self,
        ctx: &Ctx,
        backs: impl IntoIterator<Item = &'a usize>,
        here: bool,
    ) -> Vec<BTreeSet<usize>> {
        let unseen = ctx.nodes.unseen.borrow();
        let n = ctx.locals.len();
        (backs.into_iter())
            .filter_map(|u| unseen.get(u))
            .filter(|s| !(here && s.met.contains(&self.at)))
            .map(|s| s.nodes.iter().copied().filter(|&x| x < n).collect())
            .collect()
    }

    /// An unseen backing, of the owners a value reaching `reached` holds, running where `met`
    /// borrow: it may enter any instance from outside the code (one whose clauses are not known
    /// here, or a `shared` clause's own), so each borrow of such an instance's state meets it
    /// (R-Loan clause 12), checked by the caller where it supplies the owner (`Ctx::judges`,
    /// `LoanSite::Backing`), else R-Loan here, blamed on the receiver.
    fn unseen_meet(
        &mut self,
        ctx: &Ctx,
        reached: &BTreeSet<usize>,
        met: impl Fn(&Self) -> Vec<Borrower>,
        span: Span,
    ) {
        let Judges { literals, unit } = ctx.judges(reached);
        let mut borrowers = None;
        let mut loans = VecSet::new();
        for (n, c) in ctx.scope_caps() {
            let by_unit = unit != Judge::Nobody && ctx.outside(c);
            let mut by_literal = (literals.iter())
                .filter(|(_, l)| c.level <= *l || ctx.outside(c))
                .map(|(r, _)| *r)
                .peekable();
            if !by_unit && by_literal.peek().is_none() {
                continue;
            }
            let Some(s) = c.state else { continue };
            let borrowers = borrowers.get_or_insert_with(|| met(self));
            let bad: Vec<(&Borrower, bool)> = (borrowers.iter())
                .filter_map(|b| Some((b, b.of(s)?)))
                .collect();
            if bad.is_empty() {
                continue;
            }
            let mut lent = CapInfo::lent(c);
            if self.lends_no_state(c) {
                lent.remove(&c.uid);
            }
            if lent.is_empty() {
                continue;
            }
            let excl = bad.iter().any(|(_, e)| *e);
            let hold = Hold::new(LoanOf::Lent, excl);
            let held: VecSet<_> = conflicting(&lent, hold).map(|u| (u, hold)).collect();
            ctx.mark_backed_loans(by_literal, &held);
            if !by_unit {
                continue;
            }
            if let Judge::Caller(_) = unit {
                loans.union(held);
                continue;
            }
            for (b, e) in &bad {
                let why = format!(
                    "{} borrows the state of `{n}`, which the backing of an owner this code was handed may enter while the borrow is held",
                    b.who(ctx)
                );
                let hold = Hold::new(LoanOf::Lent, *e);
                self.report_loan(&lent, hold, span, (why, Vec::new()), None);
            }
        }
        // A clause's own instance is bound in no scope of it, but under a `shared` receiver
        // the backing of an owner the perform handed it (an op argument) may enter it too
        // (R-Loan clause 5): a borrow of `self`'s state that may write it meets that clause
        // there. A field's owner, and so all a `finally` is handed, was the constructor's
        // argument, whose backing predates the instance; a `resume` value is the `with`'s,
        // which outlives every backing naming the instance.
        let field = |n: &usize| {
            Some(*n) == ctx.self_deps
                || ctx.self_backs.contains(&Some(*n))
                || Some(*n) == ctx.answer
        };
        let op_arg =
            (reached.iter()).any(|n| ctx.locals[*n].kind == LocalKind::Referent && !field(n));
        if let (Some(cl), Some(s)) = (&ctx.clause, ctx.self_state)
            && cl.recv == Recv::Shared
            && !cl.finally
            && op_arg
        {
            let borrowers = borrowers.get_or_insert_with(|| met(self));
            let bad: Vec<String> = (borrowers.iter())
                .filter(|b| b.of(s) == Some(true))
                .map(|b| b.who(ctx))
                .collect();
            for who in bad {
                let why = format!(
                    "{who} borrows `self`'s state exclusively, and the backing of an owner this clause was handed may enter this `shared` instance while the borrow is held"
                );
                self.err_noted(Rule::Loan, span, why, Vec::new());
            }
        }
        if let Judge::Caller(params) = unit
            && !loans.is_empty()
        {
            ctx.mark_backed_loans(params, &loans);
        }
    }

    /// R-Loan and R-NoReentry for the loans a callee reports on its capability parameters
    /// (`InstSummary::loans`), against what this call supplies (`got`, and per callback
    /// parameter `params` the closure and argument, and per parameter its type here and what
    /// its argument reaches): a loaned instance the callee enters through another parameter, or
    /// that a callback or the backing of an owner an argument brings may enter. Which instances
    /// a loan is of its kind says (`Hold::lent`). Returns what involves this code's own
    /// parameters, by uid, for its caller.
    #[allow(clippy::type_complexity)]
    pub(in crate::check) fn summary_loans(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        loans: &Loans,
        (got, params, closures, args, (pts, per_arg)): (
            &[CapInfo],
            &[Param],
            &[Option<Rc<ClosureSig>>],
            &[Expr],
            (&[Ty], &[BTreeSet<usize>]),
        ),
        (callee, labels): (&str, &[Option<String>]),
        span: Span,
    ) -> Loans {
        let mut out = Loans::default();
        if *loans == Loans::default() {
            return out;
        }
        let who = format!("`{callee}`");
        for &(a, b, hold) in &loans.caps {
            let told = self.diags.len();
            let one = VecSet::from_iter([(a, b, hold)]);
            out.caps
                .union(self.caps_loans(Some(ctx), &one, (got, None), (&who, labels), span));
            if self.diags.len() > told
                && let Some(n) = self.held_by_passed(callee, (a, b), span)
            {
                self.diags[told].notes.push(n);
            }
        }
        for (a, g, hold) in &loans.calls {
            let Some(ga) = got.get(*a) else { continue };
            let lent = hold.lent(ga);
            let of = format!("{} {}", hold.what(), cap_named(labels, *a, true));
            let (e, closure, passed, at) = match g {
                LoanSite::Callback(g) => {
                    let Some(i) = params.iter().position(|p| &p.name == g) else {
                        continue;
                    };
                    let at = format!("across a call of `{g}`, and the closure supplied for it");
                    let (eff, passed) = ctx.supplied_eff(closures.get(i), args.get(i));
                    (eff, closures.get(i).and_then(Option::as_deref), passed, at)
                }
                // The backing an owner an argument brings, if its type here may hold one.
                LoanSite::Backing(x) => {
                    let i = params.iter().position(|p| &p.name == x);
                    let owner = |&i: &usize| pts.get(i).is_some_and(|t| self.idx.may_carry(t));
                    if let Some(i) = i.filter(owner) {
                        let o = per_arg.get(i).cloned().unwrap_or_default();
                        let why = |how: &str| {
                            format!(
                                "`{callee}` holds {of} where the backing of an owner its argument {} brings runs, which {how}",
                                i + 1
                            )
                        };
                        let lent = (&lent, *hold, true);
                        self.backing_loan(ctx, flow, lent, &o, &why, span, &mut out);
                    }
                    continue;
                }
            };
            let why = |does: &str| format!("`{callee}` holds {of} {at} {does}");
            let mut calls = passed;
            // A `portable` callback captures no exclusive instance (`ClosureSig::opaque`).
            match closure.filter(|_| hold.of == LoanOf::Receiver) {
                Some(c) => calls.extend(c.opaque.iter().cloned()),
                None => calls.extend(e.calls.iter().cloned()),
            }
            let run = Run {
                enters: &e.enters,
                backs: &e.backs,
                calls,
            };
            self.held_over(ctx, (&lent, *hold), &run, &why, span, &mut out);
        }
        out
    }

    /// What to write where `callee`, called at `span`, holds a loan of its capability parameter
    /// `a` where it enters `b` for a closure it is passed: one for an `Fn` bound says nothing of
    /// what it holds, so it is taken to hold all its row lets it (R-Canon clause 4).
    fn held_by_passed(&self, callee: &str, (a, b): (usize, usize), span: Span) -> Option<Note> {
        let f = self.idx.fn_decl(callee)?;
        let (x, y) = (&f.caps.get(a)?.effect, &f.caps.get(b)?.effect);
        let i = (f.params.iter()).position(|p| {
            let Ty::Param(t) = &p.ty else { return false };
            (TypeParam::types(&f.tparams).filter(|tp| tp.name == *t))
                .flat_map(|tp| &tp.bound.canon)
                .map(|c| self.idx.trait_row(&c.effect))
                .any(|row| row.contains(&x.as_str()) && row.contains(&y.as_str()))
        })?;
        Some(Note {
            span,
            msg: format!(
                "what is passed for `{}` may hold `{x}` where it enters `{y}`: write a `for` loop in place of a closure, or have `{callee}` take a `fn(…)`, which says what its closure holds",
                f.params[i].name
            ),
            surface: None,
        })
    }

    /// R-Loan and R-NoReentry for a loan `hold` of the instances `lent`, held by code this code
    /// runs or hands `run` to, where `run` runs: an instance it enters, a backing it runs that
    /// this code cannot see (`unseen_loan`), and a callback of this code, each its caller's to
    /// check where it is of that caller's (`out`). `why` says who holds what, and what the
    /// code run may do.
    pub(in crate::check) fn held_over(
        &mut self,
        ctx: &Ctx,
        (lent, hold): (&BTreeMap<usize, Fact>, Hold),
        run: &Run<'_>,
        why: &dyn Fn(&str) -> String,
        span: Span,
        out: &mut Loans,
    ) {
        let entered: VecSet<usize> = (run.enters.iter().chain(run.backs).copied())
            .filter(|&u| !ctx.is_stand_in(u))
            .collect();
        let hit = hits(lent, &entered);
        if !hit.is_empty() {
            let why = why("may enter that instance");
            self.report_loan(&hit, hold, span, (why, Vec::new()), None);
        }
        // Or run the backing of an owner this code was handed, which it cannot see.
        for reached in self.stand_ins(ctx, run.backs, false) {
            let why = |how: &str| {
                why(&format!(
                    "may run the backing of an owner this code was handed, which {how}"
                ))
            };
            let ours = ctx.meets_unseen(hold, &reached);
            self.unseen_loan(ctx, (lent, hold, ours), &reached, &why, span);
        }
        // What enters capability parameters of this code only its caller can tell, and of a
        // closure's own, the code handing it on (`Checker::handed_on`).
        for u in conflicting(lent, hold) {
            out.caps
                .extend(entered.iter().filter(|&&b| b != u).map(|&b| (u, b, hold)));
        }
        if run.calls.is_empty() {
            return;
        }
        // Handler code's callbacks are op arguments the perform cannot check: met here.
        if !ctx.has_caller() {
            let met = ctx.outside_lent(lent);
            let why = why(
                "may run a callback argument of this clause, which may enter that instance where the perform handing it cannot check it",
            );
            self.report_loan(&met, hold, span, (why, Vec::new()), None);
            return;
        }
        for u in conflicting(lent, hold) {
            let sites = run.calls.iter().map(|g| LoanSite::Callback(g.clone()));
            out.calls.extend(sites.map(|g| (u, g, hold)));
        }
    }

    /// R-Loan for a loan `hold` of the instances `lent`, held by code this code runs (a callee,
    /// a clause) where the backing of an owner an argument reaching `origins` brings runs
    /// (`LoanSite::Backing`): the backings in view enter what they run, recorded in `out` for
    /// this code's own caller too, and one this code cannot see is that caller's to check,
    /// marked on the parameter referents the argument reaches (`judges`), else, if `ours`,
    /// R-Loan here. `why` says what may happen there.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::check) fn backing_loan(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (lent, hold, ours): (&BTreeMap<usize, Fact>, Hold, bool),
        origins: &BTreeSet<usize>,
        why: &dyn Fn(&str) -> String,
        span: Span,
        out: &mut Loans,
    ) {
        let (kind, hold) = (hold, hold.at_backing());
        let carried = self.carried(ctx, flow, origins);
        let entered: VecSet<usize> = (carried.known.iter())
            .flat_map(|b| b.runs())
            .filter(|&u| !ctx.is_stand_in(u))
            .collect();
        for u in conflicting(lent, hold) {
            let others = entered.iter().filter(|&&e| e != u);
            out.caps.extend(others.map(|&e| (u, e, hold)));
        }
        let hit = hits(lent, &entered);
        if !hit.is_empty() {
            let why = why("may enter that instance");
            self.report_loan(&hit, hold, span, (why, Vec::new()), None);
        }
        for b in &carried.known {
            for reached in self.stand_ins(ctx, &*b.backs, false) {
                self.unseen_loan(ctx, (lent, kind, ours), &reached, why, span);
            }
        }
        if carried.unseen.is_some() {
            let reached = flow.reach(origins);
            self.unseen_loan(ctx, (lent, kind, ours), &reached, why, span);
        }
    }

    /// `backing_loan` for a backing this code cannot see, of the owners a value reaching
    /// `reached` holds: it predates the code, or the literal it is a parameter of, so it enters
    /// no instance that code installs; a loan of one from outside is its caller's or the
    /// literal's holder's to check (`judges`), else, if `ours`, R-Loan here.
    pub(in crate::check) fn unseen_loan(
        &mut self,
        ctx: &Ctx,
        (lent, hold, ours): (&BTreeMap<usize, Fact>, Hold, bool),
        reached: &BTreeSet<usize>,
        why: &dyn Fn(&str) -> String,
        span: Span,
    ) {
        let Judges { literals, unit } = ctx.judges(reached);
        let among = |known: &BTreeSet<usize>| -> VecSet<(usize, Hold)> {
            (conflicting(lent, hold).filter(|u| known.contains(u)))
                .map(|u| (u, hold))
                .collect()
        };
        for (r, l) in literals {
            let loaned = among(&ctx.uids_of(|c| c.level <= l || ctx.outside(c)));
            if !loaned.is_empty() {
                ctx.mark_backed_loans([r], &loaned);
            }
        }
        if unit == Judge::Nobody {
            return;
        }
        let loaned = among(&ctx.outside_uids());
        if loaned.is_empty() {
            return;
        }
        match unit {
            Judge::Caller(params) => ctx.mark_backed_loans(params, &loaned),
            Judge::Here if ours => {
                let met = ctx.outside_lent(lent);
                let why = why("this code cannot see");
                self.report_loan(&met, hold.at_backing(), span, (why, Vec::new()), None);
            }
            Judge::Here | Judge::Nobody => {}
        }
    }

    /// R-Loan and R-NoReentry for the loans a handler's clauses or `finally` hold on its Δ_inst
    /// and its own instance (`WithFacts`, by index; the own instance last in `got`), against what a `with`
    /// supplies: a loaned instance that a use of another may enter. Returns them by instance, as
    /// the clauses' check at the `with` would have recorded them.
    pub(in crate::check) fn site_loans(
        &mut self,
        ctx: &Ctx,
        loans: &Loans,
        got: &[&CapInfo],
        handler: &str,
        span: Span,
    ) -> Loans {
        let mut out = Loans::default();
        // The own instance's clauses are known: a loan of it is of it alone.
        let own = got.len().saturating_sub(1);
        let who = format!("a clause or `finally` of `{handler}`");
        let supplied = (got, Some(own));
        out.caps = self.caps_loans(Some(ctx), &loans.caps, supplied, (&who, &[]), span);
        for (a, g, hold) in &loans.calls {
            let Some(ga) = got.get(*a) else {
                continue;
            };
            let lent = if *a == own {
                ga.receiver()
            } else {
                hold.lent(ga)
            };
            for u in conflicting(&lent, *hold) {
                out.calls.insert((u, g.clone(), *hold));
            }
        }
        out
    }

    /// R-Loan and R-NoReentry for loans `(a, b, hold)` of the code `who` names, by index into
    /// `got`, `own` the instance whose own code it is: a loan of what `hold` is of where
    /// `got[a]` is supplied, where it may enter `got[b]`, and the backings entering it runs
    /// (`CapInfo::backs`): one this code cannot see is met as a stand-in (`unseen_loan`; no
    /// `ctx`, none is). Returns them by instance, for this code's caller.
    pub(in crate::check) fn caps_loans<G: std::borrow::Borrow<CapInfo>>(
        &mut self,
        ctx: Option<&Ctx>,
        caps: &VecSet<(usize, usize, Hold)>,
        (got, own): (&[G], Option<usize>),
        (who, labels): (&str, &[Option<String>]),
        span: Span,
    ) -> VecSet<(usize, usize, Hold)> {
        let mut out = VecSet::new();
        for &(a, b, hold) in caps {
            let (Some(ga), Some(gb)) = (got.get(a), got.get(b)) else {
                continue;
            };
            let (ga, gb) = (ga.borrow(), gb.borrow());
            let lent = if own == Some(a) {
                ga.receiver()
            } else {
                hold.lent(ga)
            };
            let inst: VecSet<usize> = gb.entered().collect();
            let stand_in = |u| ctx.is_some_and(|ctx| ctx.is_stand_in(u));
            let backs: VecSet<usize> = (gb.backs.iter().copied())
                .filter(|&u| !stand_in(u) && !inst.contains(&u))
                .collect();
            let reasons = [
                (
                    &inst,
                    "one is the other, or among the capabilities the other was given",
                ),
                (
                    &backs,
                    "entering the latter runs a backing that enters the former",
                ),
            ];
            for (entered, reason) in reasons {
                let hit = hits(&lent, entered);
                if !hit.is_empty() {
                    let why = format!(
                        "{who} holds {} {}, where it may enter {}: {reason}",
                        hold.what(),
                        cap_named(labels, a, true),
                        cap_named(labels, b, false)
                    );
                    self.report_loan(&hit, hold, span, (why, Vec::new()), None);
                }
            }
            if let Some(ctx) = ctx {
                for reached in self.stand_ins(ctx, gb.backs.iter(), false) {
                    let why = |how: &str| {
                        format!(
                            "{who} holds {} {}, where entering {} runs the backing of an owner this code was handed, which {how}",
                            hold.what(),
                            cap_named(labels, a, true),
                            cap_named(labels, b, false)
                        )
                    };
                    let ours = ctx.meets_unseen(hold, &reached);
                    self.unseen_loan(ctx, (&lent, hold, ours), &reached, &why, span);
                }
            }
            for u in conflicting(&lent, hold) {
                let pairs = inst.iter().chain(&backs);
                out.extend(pairs.filter(|&&v| v != u).map(|&v| (u, v, hold)));
            }
        }
        out
    }

    /// `Hold::rule` for a loan `hold` that a use entering the instances `hit` it may be of
    /// meets: in their modes (Mode), it conflicts under any exclusive one, under `shared` ones
    /// only if it does in any mode. Blamed on their exclusive receivers. `owned` is the type
    /// parameter inside whose values alone the borrower holds the borrow (`err_owned`).
    fn report_loan(
        &mut self,
        hit: &BTreeMap<usize, Fact>,
        hold: Hold,
        span: Span,
        (why, notes): (String, Vec<Note>),
        owned: Option<(String, Span)>,
    ) {
        let modes: Fact = hit.values().flatten().cloned().collect();
        let blame = match (hold.any_mode, modes.is_empty()) {
            (false, true) => return,
            (false, false) => vec![modes],
            (true, false) => vec![fixed()],
            (true, true) => Blame::new(),
        };
        self.err_owned((hold.rule(), span), why, (notes, blame), owned);
    }

    /// `Diag::shared_clears` for clause-9 diagnostic `d`: under `shared` its point conflicts
    /// only with an exclusive borrow of `self`, so it clears when none is live here, and a
    /// point reported twice only if both clear. Feeds `--format json`'s fix alone.
    fn mark_shared_clears(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        handed: &[Borrower],
        d: Option<usize>,
    ) {
        let Some(i) = d else { return };
        let clears = ctx.self_state.is_none_or(|s| {
            (self.borrowers(ctx, flow, &[]).iter().chain(handed)).all(|b| b.of(s) != Some(true))
        });
        let d = &mut self.diags[i];
        d.shared_clears = clears && (d.blame.len() == 1 || d.shared_clears);
    }
}

impl Ctx {
    /// The instances, by uid, of the capabilities from outside this code (`outside`) and what
    /// they reach: all that code this code was handed may enter.
    pub(in crate::check) fn outside_uids(&self) -> BTreeSet<usize> {
        self.uids_of(|c| self.outside(c))
    }

    /// The instances the capabilities in scope that `of` admits enter, by uid.
    fn uids_of(&self, of: impl Fn(&CapInfo) -> bool) -> BTreeSet<usize> {
        (self.scope_caps())
            .filter(|(_, c)| of(c))
            .flat_map(|(_, c)| c.entered())
            .collect()
    }

    /// What runs where a callee calls its callback parameter, at a call supplying closure `c`
    /// or argument `arg` for it, with the callback parameters of this code it passes on: the
    /// closure's effect, or, for a callback parameter passed on as it is, a closure calling
    /// it, whose call is a scheduling point (R-Loan clause 7), as in a closure written around
    /// it; for neither, an empty effect.
    fn supplied_eff<'c>(
        &self,
        c: Option<&'c Option<Rc<ClosureSig>>>,
        arg: Option<&Expr>,
    ) -> (Cow<'c, Eff>, BTreeSet<String>) {
        let passed = arg
            .map(|x| self.callback_args(std::slice::from_ref(x)))
            .unwrap_or_default();
        let eff = match c.and_then(|c| c.as_deref()) {
            Some(c) => Cow::Borrowed(&c.eff),
            None => {
                let mut e = Eff::default();
                e.calls.extend(passed.iter().cloned());
                Cow::Owned(e)
            }
        };
        (eff, passed)
    }

    /// Who checks the loans code holds where a backing it cannot see runs, the owner's value
    /// reaching `reached` (R-Loan clause 12).
    fn judges(&self, reached: &BTreeSet<usize>) -> Judges {
        let literals: Vec<(usize, Level)> = (reached.iter())
            .filter_map(|n| Some((*n, *self.handed.get(n)?)))
            .collect();
        let brought = |n: &usize| {
            let l = &self.locals[*n];
            !self.handed.contains_key(n) && (l.kind == LocalKind::Referent || !l.lent().is_empty())
        };
        let params: Vec<usize> = reached.iter().copied().filter(brought).collect();
        let field = |n: &usize| {
            let n = Some(*n);
            n == self.self_deps || n == self.answer || self.self_backs.contains(&n)
        };
        let unit = if !literals.is_empty() && params.is_empty() && !reached.iter().any(field) {
            Judge::Nobody
        } else if self.has_caller() || self.self_ty.is_some() {
            Judge::Caller(params)
        } else {
            Judge::Here
        };
        Judges { literals, unit }
    }
}

/// What code handed to a holder of a loan may do where the loan is held (`Checker::held_over`).
pub(in crate::check) struct Run<'e> {
    /// The instances it may enter, by uid.
    pub(in crate::check) enters: &'e VecSet<usize>,
    /// The backings it may run, a stand-in for one this code does not see among them.
    pub(in crate::check) backs: &'e VecSet<usize>,
    /// The callbacks of this code it is or may call.
    pub(in crate::check) calls: BTreeSet<String>,
}

/// Who checks a loan held where an unseen backing runs (`Ctx::judges`).
struct Judges {
    /// A closure literal's holder, for an owner handed it for a parameter: the parameter's
    /// referents, each with its level (`Ctx::handed`), marked for the literal's signature
    /// (`ClosureSig::param_backs`).
    literals: Vec<(usize, Level)>,
    unit: Judge,
}

#[derive(PartialEq, Eq)]
enum Judge {
    /// The owner is a literal's parameter alone.
    Nobody,
    /// The function's caller, which supplied the parameters whose referents these are and the
    /// capabilities whose states they are, an op of one having lent the owner, marked for its
    /// summary (`Marks::backed_loans`); none for one that came out of raw storage, whose
    /// obligations are `unsafe` code's (decision 65). Drop glue's is the destruction, which
    /// supplies `self` (`*self`) and its capabilities.
    Caller(Vec<usize>),
    /// Handler code, handed the owner by a perform or a `with` that sees no record.
    Here,
}

/// How a loan diagnostic names capability `i` of what a call supplies: by its parameter, or,
/// for a closure, a capability it captured (`labels[i]`); `first` names it in full.
fn cap_named(labels: &[Option<String>], i: usize, first: bool) -> String {
    match labels.get(i).and_then(Option::as_deref) {
        Some(n) => format!("captured capability `{n}`"),
        None if first => format!("the capability supplied for its parameter {}", i + 1),
        None => format!("the one supplied for parameter {}", i + 1),
    }
}

/// The instances of `lent` whose mode a loan `hold` conflicts with (Mode): every one where it
/// does in any mode, else the exclusive ones.
fn conflicting(lent: &BTreeMap<usize, Fact>, hold: Hold) -> impl Iterator<Item = usize> + '_ {
    (lent.iter())
        .filter(move |(_, f)| hold.any_mode || !f.is_empty())
        .map(|(u, _)| *u)
}

/// The instances of `lent` that `entered` enters, with their `excl` facts.
fn hits(lent: &BTreeMap<usize, Fact>, entered: &VecSet<usize>) -> BTreeMap<usize, Fact> {
    (lent.iter())
        .filter(|(u, _)| entered.contains(u))
        .map(|(u, f)| (*u, f.clone()))
        .collect()
}
