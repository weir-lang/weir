//! The walk at program points: R-Edge checks at a suspension, abort unwinding through the guards
//! it crosses, R-Migrate's token holds and the callback edges. Each may check guard or drop code,
//! so it is walk code; the judgements it applies are `edges`'.

use super::*;
use edges::{Borrower, By, Entrant, TokenHold, Unwound};

impl<'p> Checker<'p> {
    /// R-Edge(A) at one program point, for the abort edges that point itself takes. Each abort
    /// is a path (`unwind_on`): it runs, innermost first, the guards it crosses and the exits of
    /// the `with`s it crosses, and ends the blocks it leaves as their ends do, so what it ends
    /// still owed is judged where it ends, after the guards that might consume it ran. An abort
    /// to a `with` of this function records the state it arrives in, which the `with` joins
    /// with its normal exit. A trial's abort (`callback_edges`) carries who loses A should the
    /// rest of its unwind fail past a `with` it stops at.
    fn edge_check(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        here: &Eff,
        (span, what): (Span, &str),
        trial: Option<&TrialAbort>,
    ) {
        for &t in &here.aborts {
            let abort = here.aborts_why(|l| l == t);
            if flow.dead {
                continue;
            }
            let mut carried = self.in_flight(ctx, flow, (here, t), &abort, span);
            // A trial's abort is a closure's, run here unseen: what it carries is the
            // supplier's to see (a callback's), or a resumed body's.
            match trial {
                Some(TrialAbort::Calls(calls)) => carried.callbacks.extend(calls.iter().cloned()),
                Some(TrialAbort::Resumed) => {
                    let a = Edges { a: true, s: false };
                    carried
                        .unknown
                        .insert(Cause::Iface(IfaceStep::ResumeWithout(a)));
                }
                None => {}
            }
            // The guards run on the facts that hold here; the abort path past them carries none.
            let mut state = flow.fork();
            state.facts = flow.facts.clone();
            let u = Unwinding {
                span,
                why: abort,
                trial: trial.cloned(),
                what: what.to_string(),
                uninit: flow.uninit.keys().copied().collect(),
                carried,
                state,
            };
            self.unwind_on(ctx, flow, t, u);
        }
    }

    /// What the abort to level `t` that `here` takes, for the causes `why`, at `span`, carries
    /// there (R-Edge clause 2): a cancellation nothing; per op its fact names, a `raise` op's
    /// arguments, at their declared types, and a `fallible` op's `abort` value, the answer type
    /// of its `with` with what the fields borrow where that `with` is this unit's (`answers`),
    /// else a value only that `with` knows. An abort no op causes is a clause's own `abort(v)`,
    /// at the clause's answer type, or one this code cannot see the source of, which carries
    /// what only its target knows: a resumed body's abort or exit past its `with` (W-Exit
    /// clause 6), which a clause or `finally` takes through the resume envelope.
    pub(super) fn in_flight(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (here, t): (&Eff, Level),
        why: &Fact,
        span: Span,
    ) -> InFlight {
        let mut out = InFlight::default();
        let raises = here.raises.contains(&t);
        let own = ctx.clause.as_ref().filter(|c| c.base.outer() == t);
        for cause in why.iter() {
            let found = match cause {
                Cause::Iface(IfaceStep::ResumeWithout(_)) => {
                    out.unknown.insert(cause.clone());
                    continue;
                }
                _ if !raises => continue,
                Cause::Cap(uid, Narrowing::Kind(op, _)) => (ctx.scope_caps())
                    .find(|(_, c)| c.uid == *uid)
                    .map(|(_, c)| (c, op)),
                Cause::Cap(..) | Cause::Moves(..) | Cause::Iface(_) | Cause::Fixed => None,
            };
            let Some((c, op)) = found else {
                match own {
                    Some(cl) => out.add((cl.with_ty.clone(), BTreeSet::new(), span)),
                    None => {
                        out.unknown.insert(cause.clone());
                    }
                }
                continue;
            };
            let why = Fact::from([cause.clone()]);
            self.op_carries(ctx, flow, (c, op), (&why, span), &mut out);
        }
        out
    }

    /// What an abort through op `op` of capability `c`, caused by `why`, at `span`, carries to
    /// `c`'s `with`, added to `out`: a `raise` op's arguments, at their declared types; a
    /// `fallible` op's `abort` value, the answer type of its `with` with what the fields borrow
    /// where that `with` is this unit's (`answers`), else a value only that `with` knows
    /// (`InFlight::unknown`); nothing for any other kind.
    fn op_carries(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (c, op): (&CapInfo, &str),
        (why, span): (&Fact, Span),
        out: &mut InFlight,
    ) {
        let Some(decl) = self.op_subst(&c.sig.effect, &c.sig.args, op) else {
            return;
        };
        match c.sig.kinds.get(op).copied().unwrap_or(decl.kind) {
            Kind::Raise => {
                let region = |x: &str| match (x, c.sig.region.as_deref()) {
                    (AMBIENT, Some(r)) => r.to_string(),
                    _ => x.to_string(),
                };
                for p in &decl.params {
                    out.add((p.ty.map_regions(&region), BTreeSet::new(), span));
                }
            }
            Kind::Fallible => match ctx.answers.iter().rev().find(|(l, ..)| *l == c.level) {
                Some((_, ty, node)) => {
                    let origins = node.map(|n| flow.origins(n).clone()).unwrap_or_default();
                    out.add((ty.clone(), origins, span));
                }
                None => {
                    out.unknown.extend(why.iter().cloned());
                }
            },
            Kind::Tail | Kind::Terminal | Kind::Linear | Kind::Once => {}
        }
    }

    /// In a function's or handler's body instance, an abort through capability parameter (or
    /// Δ_inst capability) `uid` carries, across a move of the task (`moves`), a value only the
    /// code supplying it sees: whether that value may move is decided where it is supplied, so
    /// the summary hands the hold there (`InstSummary::holds_aborts`, `WithFacts::holds_aborts`).
    /// At the root, whose capabilities' aborts end the run, nothing reads the value. Whether it
    /// was handed on.
    pub(super) fn defer_abort_hold(&mut self, ctx: &Ctx, uid: usize, moves: &Fact) -> bool {
        if self.scope.root.is_some() && ctx.cap_index.contains_key(&uid) {
            return true;
        }
        let param = self.unit.as_ref().is_some_and(|us| us.contains(&uid));
        let Some(holds) = self.abort_holds.as_mut().filter(|_| param) else {
            return false;
        };
        holds.entry(uid).or_default().extend(moves.iter().cloned());
        true
    }

    /// In a function's body instance or a clause, an abort out of the closure supplied for
    /// callback parameter `g` (a clause's callback argument) carries, across a move of the task
    /// (`moves`), what only its supplier sees: the summary hands the hold there
    /// (`CallbackSummary::aborts_held`, judged against the closure the caller supplies;
    /// `ClauseCheck::aborts_args`, against the one the perform site supplies). Whether it was.
    pub(super) fn defer_callback_abort(&mut self, g: &str, moves: &Fact) -> bool {
        let Some(holds) = self.cb_abort_holds.as_mut() else {
            return false;
        };
        holds
            .entry(g.to_string())
            .or_default()
            .extend(moves.iter().cloned());
        true
    }

    /// R-Migrate where code a call or `with` runs (`doing`, at `span`) may move the task
    /// (`moves`) on the path of an abort through `c`, the capability supplied there: what that
    /// abort carries (`op_carries`, every op of `c` that aborts) is judged (`judge_carried`).
    pub(super) fn abort_hold_check(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        c: &CapInfo,
        moves: &Fact,
        (span, doing): (Span, &str),
    ) {
        let mut carried = InFlight::default();
        for (op, &k) in c.sig.kinds.iter() {
            if matches!(k, Kind::Raise | Kind::Fallible) {
                let why = c.kind_cause(op, ONLY_A);
                self.op_carries(ctx, flow, (c, op), (&why, span), &mut carried);
            }
        }
        self.judge_carried(ctx, flow, &carried, moves, (span, doing));
    }

    /// R-Migrate where a callee may move the task (`moves`) on the path of an abort out of the
    /// closure supplied for a callback parameter, whose effect is `eff` (`doing`, at `span`):
    /// what each of its aborts carries (`in_flight`) is judged (`judge_carried`), and a callback
    /// of this code it calls or passes on takes the hold (`callbacks`).
    pub(super) fn closure_abort_check(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (eff, callbacks): (Option<&Eff>, &BTreeSet<String>),
        moves: &Fact,
        (span, doing): (Span, &str),
    ) {
        let mut carried = InFlight::default();
        for (e, &t) in eff
            .iter()
            .flat_map(|e| e.aborts.iter().map(move |t| (e, t)))
        {
            let why = e.aborts_why(|l| l == t);
            carried.join(self.in_flight(ctx, flow, (e, t), &why, span));
        }
        carried.callbacks.extend(callbacks.iter().cloned());
        self.judge_carried(ctx, flow, &carried, moves, (span, doing));
    }

    /// What an abort carries (`carried`) where code a call or `with` runs may move the task
    /// (`moves`; `doing`, at `span`): each value must be portable with what it borrows; one only
    /// a capability's or callback's supplier sees is handed on (`defer_abort_hold`,
    /// `defer_callback_abort`) or refused.
    fn judge_carried(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        carried: &InFlight,
        moves: &Fact,
        (span, doing): (Span, &str),
    ) {
        for (ty, origins, _) in &carried.values {
            let held = match self.portable(ty) {
                false => Some(format!("non-portable `{ty}`")),
                true => (self.non_portable_dep(ctx, flow, origins))
                    .map(|d| format!("`{ty}`, which borrows {}", ctx.non_portable_storage(d))),
            };
            if let Some(held) = held {
                let msg = format!("{doing}, and that abort carries {held} to its `with`");
                self.err_blamed(Rule::Migrate, span, msg, Vec::new(), vec![moves.clone()]);
            }
        }
        let unknown: Fact = (carried.unknown.iter())
            .filter(|c| match c {
                Cause::Cap(uid, Narrowing::Kind(..)) => !self.defer_abort_hold(ctx, *uid, moves),
                Cause::Cap(..) | Cause::Moves(..) | Cause::Iface(_) | Cause::Fixed => true,
            })
            .cloned()
            .collect();
        let callbacks: Vec<&String> = (carried.callbacks.iter())
            .filter(|g| !self.defer_callback_abort(g, moves))
            .collect();
        if !unknown.is_empty() || !callbacks.is_empty() {
            let msg = format!(
                "{doing}, and that abort carries a value only the code supplying it sees (a `fallible` clause's `abort` value, or a callback's), which may not be portable"
            );
            let blame = match unknown.is_empty() {
                true => vec![moves.clone()],
                false => vec![moves.clone(), unknown],
            };
            self.err_blamed(Rule::Migrate, span, msg, Vec::new(), blame);
        }
    }

    /// Abort path `u` to level `t`, taken at `self.at`, runs the guards and ends the locals of
    /// this code unit up to the innermost `with` it crosses, where it stops (`Flow::unwinding`
    /// of `into`): that `with` runs its exit on it at its end and goes on from there
    /// (`unwind_past`). Past the last `with` it crosses, it reaches its target: an abort to a
    /// `with` of this code is a second exit of that `with`. Any other leaves the code unit:
    /// only what it leaves behind through `&mut` parameters matters there (R-Store), so such a
    /// path keeps just its origins, and no ownership to disagree on where paths join.
    pub(super) fn unwind_on(&mut self, ctx: &mut Ctx, into: &mut Flow, t: Level, u: Unwinding) {
        let Unwinding {
            span,
            why,
            trial,
            what,
            uninit,
            carried,
            state,
        } = u;
        let stop = ctx.withs.last().copied().filter(|&w| w > t);
        let bound = stop.unwrap_or(t);
        let lands = std::mem::replace(&mut ctx.guard_lands, ctx.withs.contains(&t));
        let unwound = self.unwind(ctx, state, bound, (span, &carried));
        ctx.guard_lands = lands;
        let (mut state, ended) = match unwound {
            Ok(done) => done,
            Err(Unwound::Moved(id)) => {
                let msg = format!(
                    "{what} may abort through a guard that names `{}`, which is moved or consumed by then (by this code or by an inner guard on the same abort)",
                    ctx.locals[id].label()
                );
                self.err_blamed(Rule::GuardMoved, span, msg, Vec::new(), vec![why]);
                return;
            }
            Err(Unwound::Dep(id, dep)) => {
                let (rule, lost) = ctx.lost_rule(dep);
                let msg = format!(
                    "{what} may abort through a guard that uses `{}`, which then depends on {lost}",
                    ctx.locals[id].label(),
                );
                self.err_blamed(rule, span, msg, Vec::new(), vec![why]);
                return;
            }
            Err(Unwound::Release(id, dep)) => {
                let msg = format!(
                    "{what} may abort past the end of `{}`'s scope, whose release gives its region back through its backing, and `{}` depends on {}",
                    ctx.locals[id].label(),
                    ctx.locals[id].label(),
                    ctx.locals[dep].lost()
                );
                self.err_blamed(Rule::Escape, span, msg, Vec::new(), vec![why]);
                return;
            }
        };
        // What the abort unwinds ends where it ends it, after the guards it crossed by then
        // ran, as at a block end (R-Edge clauses 3 and 5, R-Init clause 4): partly initialised
        // storage holding fields that need destruction is R-Init; a value still owed (one owned
        // where the abort was taken that no guard consumed, or one a guard initialised) breaks
        // the rule a block end names (`owed_rule`), R-Edge in R-Linear's place.
        for (id, held) in ended {
            let l = &ctx.locals[id];
            if held == init::Held::Part {
                let msg = format!(
                    "{what} may abort while `{}` is partly initialised, holding fields that need destruction",
                    l.label()
                );
                self.err_blamed(Rule::Init, span, msg, Vec::new(), vec![why.clone()]);
                continue;
            }
            let (rule, why_owed, how) = match self.owed_rule(l) {
                Rule::Held => (Rule::Held, "`held` parameter", "made a task"),
                Rule::Linear => (Rule::Edge, "linear value", "consumed"),
                rule => (rule, "needs-drop value", "destroyed"),
            };
            let blame = vec![why.clone(), answer_cause(l.ty(), IfaceStep::AnswerForget)];
            let notes = LocalInfo::held_note(l);
            // A guard on the path that names it and leaves it owed (re-initialising it) is no
            // place for a fix to add one.
            let named =
                (ctx.guards.iter()).any(|g| g.site.level > bound && g.touched.contains(&id));
            if uninit.contains(&id) || named {
                let did = if named { "uses" } else { "initialises" };
                let msg = format!(
                    "{what} may abort through a guard that {did} `{}: {}`, which is not {how} before the abort ends its scope",
                    l.label(),
                    l.ty()
                );
                self.err_blamed(rule, span, msg, notes, blame);
                continue;
            }
            let msg = format!(
                "{what} may abort, and {why_owed} `{}: {}` is live and unguarded",
                l.label(),
                l.ty()
            );
            if let Some(i) = self.err_blamed(rule, span, msg, notes, blame)
                && rule != Rule::Held
            {
                self.diags[i].unguarded = Some(Unguarded {
                    name: l.label(),
                    var: matches!(l.kind, LocalKind::Var(_)),
                    ty: l.ty().clone(),
                });
            }
        }
        if ctx.withs.contains(&t) {
            self.unwound_holders(ctx, &state, (t, bound), span);
        }
        if let Some(w) = stop {
            let key = (t, self.at, trial.is_some());
            let u = Unwinding {
                span,
                why,
                trial,
                what,
                uninit,
                carried,
                state,
            };
            self.join_unwinding(ctx, &mut into.unwinding, w, key, u, span);
            return;
        }
        // An abort to a `with` of this code brings it the facts at the abort, after the code it
        // ran forgot what it may write and the guards and exits it crossed ran, but those naming
        // the locals it ended; the `with`'s end forgets unknown writes on the joined path.
        let (key, state) = if ctx.withs.contains(&t) {
            (state.facts).retain_locals(&ctx.fields.borrow(), |id| ctx.locals[id].level <= t);
            (t, state)
        } else {
            state.facts = state.facts.unstable_only();
            self.init_out_abort(ctx, &state, (span, &what), &why);
            let exit = Flow {
                origins: state.origins,
                stores: state.stores,
                elided_gains: state.elided_gains,
                abort_why: why,
                ..Flow::default()
            };
            (OUTER, exit)
        };
        self.join_aborted(ctx, &mut into.aborted, key, state, span);
    }

    /// What an abort leaves of `state` up to level `bound` (its target, or a `with` it stops
    /// at), at `span`, carrying `carried`: each guard above `bound` it crosses has run,
    /// innermost first, checked on the state the abort reaches it in (`run_guard`), after the
    /// guarded expression's blocks around the abort point and its pending operands have ended
    /// (their locals gone, the cross-thread children they hold joined); then the locals it
    /// unwinds are gone. With it, each local it ends with what that still owed where it ended
    /// (`ends_owing`), for `unwind_on` to judge. A crossed guard must find every local it uses
    /// (`GuardFrame::touched`) still owned, and what those depend on (W-GuardMoved, R-Escape);
    /// an owner it unwinds must find what it depends on owned when its release runs (R-Owner
    /// clause 7).
    pub(super) fn unwind(
        &mut self,
        ctx: &mut Ctx,
        mut state: Flow,
        t: Level,
        (span, carried): (Span, &InFlight),
    ) -> Result<(Flow, Vec<(usize, init::Held)>), Unwound> {
        let crossed: Vec<usize> = (0..ctx.guards.len())
            .rev()
            .filter(|&gi| ctx.guards[gi].site.level > t)
            .collect();
        let mut ended = Vec::new();
        // The locks the path leaves, innermost last: each callback it leaves releases its lock
        // before any code outside the callback runs (W-ClosureBorrow clause 9).
        let mut held = ctx.locks.clone();
        for gi in crossed {
            let depth = ctx.guards[gi].site.scopes;
            while let Some(run) = held.pop_if(|run| run.scopes >= depth) {
                self.end_lock(ctx, &mut state, &run);
            }
            let inner: Vec<usize> = (ctx.scopes.iter().skip(depth).flatten())
                .filter_map(|(_, b)| match *b {
                    Binding::Local(x) => Some(x),
                    Binding::Cap(_) | Binding::Region(_) => None,
                })
                .collect();
            // The cross-thread children of its blocks join; the blocks then end, so an outer
            // guard's blocks find them gone.
            for &c in &inner {
                if state.get(c)
                    && let Some(lost) = self.joined(ctx, &state, c)
                {
                    self.joined_err(ctx, c, lost, span);
                }
            }
            // Their owners, and its pending operands', are released as they end, before the
            // guard runs and before anything outside it ends (R-Owner clause 13).
            let operands = ctx.pending[ctx.guards[gi].site.pending..].to_vec();
            let released = self.unwound_releases(ctx, &mut state, |id| {
                inner.contains(&id) || operands.contains(&id)
            })?;
            for &x in &inner {
                let held = self.ends_owing(ctx, &mut state, x, true);
                ended.extend(held.map(|h| (x, h)));
            }
            // So do the guarded expression's operands pending at the abort point, which the
            // guard, run at its site, cannot see.
            for x in operands {
                if state.get(x)
                    && let Some(lost) = self.joined(ctx, &state, x)
                {
                    self.joined_err(ctx, x, lost, span);
                }
                let held = self.ends_owing(ctx, &mut state, x, true);
                ended.extend(held.map(|h| (x, h)));
            }
            // The guard finds what those releases' backings wrote, and what it still borrows
            // meets them (R-Loan).
            self.enter_unwound(ctx, &mut state, &released, span);
            // What it uses must be owned, with what that depends on (W-GuardMoved, R-Escape).
            // `run_guard` judges the same uses again, but this failure needs the abort's A
            // edge (R-Bound), so inference may narrow the abort away instead.
            for &id in &ctx.guards[gi].touched {
                if self.dead(ctx, &state, id) {
                    return Err(Unwound::Moved(id));
                }
                let ty = ctx.locals[id].ty();
                if let Some(dep) =
                    self.lost_dep(ctx, &state, (ty, By::Use), state.origins(id), Some(id))
                {
                    return Err(Unwound::Dep(id, dep));
                }
                // A copy local is never dead to `lost_dep`; its block ended here all the same.
                let reach = state.reach(state.origins(id));
                if let Some(&x) = inner.iter().find(|x| reach.contains(x)) {
                    return Err(Unwound::Dep(id, x));
                }
            }
            if let Some(at) = self.at {
                let guard = ctx.guards[gi].expr;
                self.visit(Edge::Guard { at, guard });
            }
            self.run_guard(ctx, &mut state, gi, (span, carried));
        }
        while let Some(run) = held.pop_if(|run| run.level > t) {
            self.end_lock(ctx, &mut state, &run);
        }
        for c in ctx.in_scope() {
            if ctx.locals[c].level > t
                && state.get(c)
                && let Some(lost) = self.joined(ctx, &state, c)
            {
                self.joined_err(ctx, c, lost, span);
            }
        }
        let released = self.unwound_releases(ctx, &mut state, |id| ctx.locals[id].level > t)?;
        // An `&out` referent is the caller's storage: where the abort leaves the function, it is
        // judged as the caller takes it (`init_out_abort`). Each other local ends, with what it
        // still owes if it is a value in scope here.
        let n = ctx.locals.len();
        let mut scoped = vec![false; n];
        for id in ctx.in_scope() {
            scoped[id] = true;
        }
        // Only storage this path owns, may own or holds uninitialised has anything to end: a
        // local made and ended before the abort point is neither (`ends_owing` finds nothing).
        let mut ending: Vec<bool> = state.owned.iter().copied().take(n).collect();
        ending.resize(n, false);
        for &id in state.maybe.iter().chain(state.uninit.keys()) {
            if let Some(e) = ending.get_mut(id) {
                *e = true;
            }
        }
        // An element range owns nothing and ends only with the storage or shape it depends on
        // (R-Disjoint clause 6): a range of storage the abort leaves intact outlives it.
        let outs: Vec<usize> = ctx.nodes.out_refs.values().copied().collect();
        let ends =
            |id: usize| ctx.locals[id].level > t && ctx.locals[id].kind != LocalKind::Element;
        for id in (0..n).filter(|&id| ending[id] && ends(id)) {
            if !outs.contains(&id) {
                let held = self.ends_owing(ctx, &mut state, id, scoped[id]);
                ended.extend(held.map(|h| (id, h)));
            }
        }
        state.aborted.clear();
        state.unwinding.clear();
        state.exits.clear();
        self.enter_unwound(ctx, &mut state, &released, span);
        Ok((state, ended))
    }

    /// Each release of `released`, locals an abort ended together, enters its owner's backings
    /// where the abort unwinds it, once they are all gone: none of them holds a borrow it
    /// meets. The effect of entering them was charged where the owner was created.
    fn enter_unwound(&mut self, ctx: &mut Ctx, state: &mut Flow, released: &[usize], span: Span) {
        for &id in released {
            let (ty, origins) = (ctx.locals[id].ty().clone(), state.origins(id).clone());
            let held = (&ty, &origins);
            let at = (self.at.map(Point::At), span);
            let _ = self.release_value(ctx, state, held, Released::Unwound(id), at);
        }
    }

    /// The owners an abort unwinds in `state`, of the locals `ending` that end together, give
    /// their storage back through their backings (R-Owner clause 9), the last declared first:
    /// what each depends on must still be owned, by no local gone before it (R-Owner clause 13).
    /// Returns them in that order.
    fn unwound_releases(
        &self,
        ctx: &Ctx,
        state: &mut Flow,
        ending: impl Fn(usize) -> bool,
    ) -> Result<Vec<usize>, Unwound> {
        let released: Vec<usize> = (ctx.in_scope())
            .filter(|&id| ending(id) && self.released_owner(ctx, state, id))
            .collect();
        let mut gone = Vec::with_capacity(released.len());
        for id in released.into_iter().rev() {
            let held = (ctx.locals[id].ty(), By::Use);
            if let Some(dep) = self.lost_dep(ctx, state, held, state.origins(id), Some(id)) {
                return Err(Unwound::Release(id, dep));
            }
            gone.push((id, state.give_up(id)));
        }
        let released = gone.iter().map(|(id, _)| *id).collect();
        for (id, was) in gone {
            state.take_back(id, was);
        }
        Ok(released)
    }

    /// What a point's code does, in run order (R-Edge's `D` and `S` clauses): in `finally`, it
    /// enters the own capability's clauses as it starts (`own_entered`, which `entry_check`
    /// applies to what the point's entry enters), then may migrate, abort on the state that
    /// leaves, and let code enter this clause's own instance while it holds its state, where
    /// what the point's code is `handed` is held as a live borrow is (R-Loan clause 5).
    pub(super) fn point_check(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (here, handed): (&Eff, &[Borrower]),
        span: Span,
        what: &str,
    ) {
        if self.probe.is_some() {
            self.probe_edge(ctx, flow, here, span, what);
        }
        // Before anything the point does inside: its abort paths find the clauses' writes
        // (decision 844). A body `resume` or `cancel` drives enters the own instance at the
        // point only (`drive`), not in its entry.
        self.own_entered(ctx, flow, &here.enters, (span, what));
        self.migration_check(ctx, flow, here, handed, (span, what));
        self.edge_check(ctx, flow, here, (span, what), None);
        // The same scheduling point may run code that enters this instance while the clause
        // holds its state (R-Loan clause 5): other tasks at an S edge through an outer
        // capability, else, under a `shared` receiver, whatever a suspension inside, or inside a
        // callee, closure, callback or clause this point runs, lets run (decisions 2202, 13502).
        let Some(cl) = (ctx.clause.as_ref()).filter(|_| here.schedules()) else {
            return;
        };
        let who = match here.susp.iter().any(|&t| t < cl.base) {
            true => Entrant::Tasks(here),
            false => Entrant::Sched(here),
        };
        self.own_entry(ctx, flow, handed, who, span, what);
    }

    /// One point's run-order effects, applied in order before what follows it: the code `u`
    /// says runs here enters what it enters (`entry_check`), then does what `here` says
    /// (`point_check`). Returns the loans its entry meets that only the caller can check.
    pub(super) fn run_point(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (here, u): (&Eff, Use<'_>),
        span: Span,
        what: &str,
    ) -> Loans {
        let loans = match u.entry {
            Some(entry) => self.entry_check(ctx, flow, entry, u.handed, false, (span, what)),
            None => Loans::default(),
        };
        let met = match u.met {
            Met::None => Vec::new(),
            Met::Untyped => Borrower::untyped(flow, u.handed),
            Met::Typed(closures, tys, called) => {
                let mut met = self.typed(ctx, flow, closures, tys, u.handed);
                if let Some(id) = called {
                    let l = &ctx.locals[id];
                    met.push(self.borrower(ctx, flow, (&l.closure, l.ty(), flow.origins(id))));
                }
                met
            }
        };
        self.point_check(ctx, flow, (here, &met), span, what);
        loans
    }

    /// R-Migrate at a point whose code does `here`: the suspension state that moves must be
    /// portable, and every other non-portable token in scope is left behind on this path
    /// (`leave_behind`).
    pub(super) fn migration_check(
        &mut self,
        ctx: &Ctx,
        flow: &mut Flow,
        here: &Eff,
        _handed: &[Borrower],
        (span, what): (Span, &str),
    ) {
        // A `strict` handler moves the whole task, with this frame, even when it was installed
        // below this point and the S edge itself stays inside.
        if !here.migrates() {
            return;
        }
        let (doing, state) = self.moving(ctx, here, what);
        let mut reached = BTreeSet::new();
        let moves = here.strict_why();
        // The one token whose handler moves the task, when its migration is the only cause.
        let mut movers = moves.iter().map(|c| match c {
            Cause::Moves(u, _) => Some(*u),
            Cause::Cap(..) | Cause::Iface(_) | Cause::Fixed => None,
        });
        let first = movers.next().flatten();
        let mover = first.filter(|u| movers.all(|m| m == Some(*u)));
        let how = (&doing[..], state, mover.map(|m| (m, &moves)));
        let hold = (&mut reached, None);
        let (fails, held) = self.start_hold(ctx, flow, how, hold);
        let deepest = here.susp.iter().max().copied();
        for msg in self.capturing_ops_failures(ctx, flow, &held, (&doing, deepest)) {
            self.err(Rule::Migrate, span, msg);
        }
        let admits = self.admits(ctx, here);
        for (msg, notes, held) in fails {
            let blame = vec![moves.clone(), held];
            let d = self.err_blamed(Rule::Migrate, span, msg, notes, blame);
            if let Some(d) = d.and_then(|i| self.diags.get_mut(i))
                && d.admits.is_none()
            {
                d.admits.clone_from(&admits);
            }
        }
        ctx.mark_migrated(reached, &moves);
        self.leave_behind(ctx, flow, (span, &doing), &held, &VecSet::new(), &moves);
    }

    /// The hold at a point that may move the task with the frames up to it (R-Migrate clause
    /// 1), and the tokens it holds: this frame's state and tokens (`migrate_failures`, `mover`
    /// and `cbs` as there). One routine for every point that may move the task this unit sees:
    /// its own migration point (`migration_check`) and a callback call, which the callback's pin
    /// records for the caller (`hold_calls`).
    #[allow(clippy::type_complexity)]
    pub(super) fn start_hold<'c>(
        &mut self,
        ctx: &'c Ctx,
        flow: &Flow,
        (doing, state, mover): (&str, &str, Option<(usize, &Fact)>),
        (reached, cbs): (&mut BTreeSet<usize>, Option<&mut BTreeSet<usize>>),
    ) -> (
        Vec<(String, Vec<Note>, Fact)>,
        Vec<(TokenHold<'c>, &'c CapInfo)>,
    ) {
        let held = self.held_tokens(ctx, flow);
        let how = (doing, state, mover);
        let fails = self.migrate_failures(ctx, flow, how, &held, reached, cbs);
        (fails, held)
    }

    /// The capability tokens the suspension state holds here, each with how: those later code
    /// names, those the drop glue and reclaim (`free⟨r⟩`) of a live value resolve lexically,
    /// and those a guard in force uses. Every other token in scope is left behind
    /// (`leave_behind`).
    pub(super) fn held_tokens<'c>(
        &mut self,
        ctx: &'c Ctx,
        flow: &Flow,
    ) -> Vec<(TokenHold<'c>, &'c CapInfo)> {
        let mut held: Vec<(TokenHold, &CapInfo)> = Vec::new();
        let mut uids = crate::fxhash::FxSet::default();
        let mut hold = |c: &'c CapInfo, how: TokenHold<'c>| {
            if uids.insert(c.uid) {
                held.push((how, c));
            }
        };
        for (n, c) in ctx.scoped_caps() {
            let visible = matches!(ctx.lookup(n), Some(Binding::Cap(d)) if d.uid == c.uid);
            if visible && self.live.local_used(&ctx.live, n) {
                hold(c, TokenHold::Named(n));
            }
        }
        let mut owned = crate::fxhash::FxMap::<String, bool>::default();
        for id in self.live(ctx, flow) {
            if !self.owes(&ctx.locals[id]) {
                continue;
            }
            let dr = self.drop_row(ctx.locals[id].ty());
            for g in &dr.glue {
                for p in g.s.drop.iter().flat_map(|d| &d.caps) {
                    if let Ok(super::droprow::GlueCap::Cap(c)) =
                        self.glue_cap(Some(ctx), super::droprow::Supply::Site(&[]), g, p)
                    {
                        hold(c, TokenHold::Glue(c.sig.key(), id));
                    }
                }
            }
            for pname in &dr.params {
                if let Some(tp) = tp_lookup(self.scope.tparams.tps(), pname)
                    && let Some(ds) = &tp.bound.drops
                {
                    for (cname, _) in ds {
                        if let Some(Binding::Cap(c)) = ctx.lookup(cname) {
                            hold(c, TokenHold::Drops(cname.clone(), id));
                        }
                    }
                }
            }
            // Many live values free the same few regions: each region's owner is looked up
            // once per point (`region_owned` scans the locals).
            for r in &dr.frees {
                let is_owned = match owned.get(r) {
                    Some(&o) => o,
                    None => *owned.entry(r.clone()).or_insert(self.region_owned(ctx, r)),
                };
                if !is_owned && let Some(c) = ctx.free_cap(r) {
                    hold(c, TokenHold::Free(id));
                }
            }
        }
        for (n, c) in ctx.scope_caps() {
            if ctx.guards.iter().any(|g| g.caps.contains(&c.uid)) {
                hold(c, TokenHold::Guard(n));
            }
        }
        held
    }

    /// The edges a callback call may take here (R-Envelope): the largest set R-Edge admits.
    /// Its abort leaves the function, crossing every guard and `with` in force: when a callback
    /// called here may still abort (`aborts`), it is that abort, checked where it runs
    /// (`edge_check`, which runs the guards, and `unwind_past` at each `with` it crosses), as a
    /// trial. A is admitted when the trial finds nothing, and its abort path then stands;
    /// otherwise the trial leaves no trace, and `who` loses A instead. Past a `with`, the rest
    /// of the trial runs at the `with`'s end, where a failure takes A from `who` then.
    pub(super) fn callback_edges(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (aborts, who): (bool, TrialAbort),
        span: Span,
    ) -> Edges {
        // An exclusive clause holds its receiver loan: a callback's S edge would carry it
        // across a suspension (R-Loan).
        let s = !ctx
            .clause
            .as_ref()
            .is_some_and(|c| c.recv == Recv::Excl && !c.allocator && OUTER < c.base);
        if !aborts || flow.dead {
            return Edges { a: true, s };
        }
        let mut here = Eff::default();
        here.aborts.insert(OUTER);
        let what = "a callback called here";
        let failed = self.abort_trial(ctx, flow, |c, ctx, flow| {
            c.edge_check(ctx, flow, &here, (span, what), Some(&who));
        });
        Edges { a: !failed, s }
    }

    /// The abort paths stopped at the `with` at level `w` (`Flow::unwinding`), at its end: on
    /// each, the `with`'s exit runs (`exit`: its `finally` and the state's drop, at the `with`,
    /// expression `with`, with what the abort carries and where it was taken), then the rest
    /// of its unwind from its abort point (`unwind_on`), in the context of the `with`'s end,
    /// which the guards and `with`s outside it enclose. A trial's path is a trial still: should
    /// it fail here, its abort is not admitted after all, and who it names loses A
    /// (`callback_edges`).
    pub(super) fn unwind_past(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        (w, with): (Level, Option<ExprId>),
        exit: &mut WithExitRun<'_, 'p>,
    ) {
        let Some(paths) = flow.unwinding.remove(&w) else {
            return;
        };
        for ((t, at, _), mut u) in paths {
            let trial = u.trial.clone();
            let rest = |c: &mut Self, ctx: &mut Ctx, flow: &mut Flow| {
                if let (Some(at), Some(with)) = (at, with) {
                    c.visit(Edge::Finally { at, with });
                }
                exit(c, ctx, &mut u.state, (&u.carried, u.span));
                // The `with`'s exit ran handler code.
                c.forget_unknown_writes(ctx, &mut u.state);
                let outer = std::mem::replace(&mut c.at, at);
                c.unwind_on(ctx, flow, t, u);
                c.at = outer;
            };
            match trial {
                None => rest(self, ctx, flow),
                Some(who) => {
                    if self.abort_trial(ctx, flow, rest) {
                        let not_a = Edges { a: false, s: true };
                        match who {
                            TrialAbort::Calls(calls) => ctx.restrict_callbacks(&calls, not_a),
                            TrialAbort::Resumed => {
                                ctx.resumed = ctx.resumed.map(|e| e.intersect(not_a));
                            }
                        }
                    }
                }
            }
        }
    }
}

/// The exit a `with` runs on an abort path it stops (`unwind_past`): on the checker, the context
/// and the path's state, with what the abort carries and where it was taken.
pub(super) type WithExitRun<'a, 'p> =
    dyn FnMut(&mut Checker<'p>, &mut Ctx, &mut Flow, (&InFlight, Span)) + 'a;
