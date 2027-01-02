//! R-Migrate and R-Spawn: what may move with a task at a migration point, the tokens the
//! suspension state holds and those left behind, and what a task on another thread captures.

use super::*;
use crate::check::loanstate::LoanPlace;
use crate::check::path::is_elements;

impl<'p> Checker<'p> {
    /// Whether code after the current point reads field `name` of `self`, one of `fields`.
    fn self_field_read(&self, ctx: &Ctx, fields: &[Param], name: &str) -> bool {
        (field_position(fields, name).and_then(|i| self.live.self_field(i)))
            .is_some_and(|u| self.live.used(&ctx.live, u))
    }

    /// What moves the task at a migration point `what` (R-Migrate), and what holds the state
    /// that moves: a suspension under the migrating handler of the tokens with that S edge (a
    /// `strict` one, or one whose clauses migrate; for a capability parameter, one its bound
    /// admits, as written or as its effect's default), else a clause run inline that moves the
    /// task, of the tokens whose clauses may.
    pub(in crate::check) fn moving(
        &self,
        ctx: &Ctx,
        here: &Eff,
        what: &str,
    ) -> (String, &'static str) {
        let names = |uids: &mut dyn Iterator<Item = usize>| {
            let ns: Vec<String> = (uids.filter_map(|u| ctx.cap_name(u)))
                .map(|n| format!("`{n}`"))
                .collect();
            ns.join(", ")
        };
        if !here.resumes.is_empty() {
            let (mut strict, mut other, mut admits) = (Vec::new(), Vec::new(), Vec::new());
            for &u in &here.resumes {
                match (
                    self.cap_param(ctx, u),
                    ctx.scope_caps().find(|(_, c)| c.uid == u),
                ) {
                    (Some(p), _) => admits.push((u, p)),
                    (None, Some((_, c))) if c.sig.attrs.policy != Policy::Strict => other.push(u),
                    (None, _) => strict.push(u),
                }
            }
            let mut under = Vec::new();
            if !strict.is_empty() || (other.is_empty() && admits.is_empty()) {
                under.push(match names(&mut strict.into_iter()) {
                    ns if ns.is_empty() => "a `strict` migrating handler".to_string(),
                    ns => format!("the `strict` migrating handler of {ns}"),
                });
            }
            if !other.is_empty() {
                let ns = names(&mut other.into_iter());
                under.push(format!(
                    "the handler of {ns}, whose clauses may migrate the task"
                ));
            }
            for (u, p) in admits {
                let n = ctx.cap_name(u).unwrap_or_else(|| p.name.clone());
                let why = match (p.bound.opt_in.contains(&BoundOptIn::Migrates), p.bound.span) {
                    (true, None) => format!("`{}`'s default is `migrates`", p.effect),
                    (true, Some(_)) => "its bound says `migrates`".to_string(),
                    (false, _) => "its bound does not exclude one".to_string(),
                };
                under.push(format!("a migrating handler, which `{n}` admits ({why})"));
            }
            let doing = format!("{what} may suspend under {}", under.join(", or "));
            return (doing, "the suspension state");
        }
        (
            format!("{what} may move the task to another thread"),
            "the moving task",
        )
    }

    /// R-Migrate clause 4: a value that crosses between a `strict` handler's continuation,
    /// which may run on another thread, and the code that resumed it (`what`: the `resume`
    /// value, the `with`'s value, an exit's or abort's value leaving the body) is moved state,
    /// so its type and the storage it borrows (`origins`) must be portable.
    pub(in crate::check) fn crossing_check(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (ty, origins): (&Ty, &BTreeSet<usize>),
        (what, handler): (&str, &str),
        span: Span,
    ) {
        let held = if !self.portable(ty) {
            format!("non-portable `{ty}`")
        } else if let Some(d) = self.non_portable_dep(ctx, flow, origins) {
            format!("`{ty}`, which borrows {}", ctx.non_portable_storage(d))
        } else {
            return;
        };
        let msg = format!(
            "{what} crosses between {handler}'s continuation, which may run on another thread, and the code that resumes it, and it is {held}"
        );
        self.err(Rule::Migrate, span, msg);
    }

    /// R-Migrate clauses 11 and 12: a token the moved frames may perform on, since a capturing
    /// op's clause runs where the code below its `with` runs, has `once` and `linear` ops whose
    /// parameter and result types are portable (decisions 13681, 13690, 13691). The tokens are
    /// those the suspension state holds (`held`), those a pending `finally` uses, each with
    /// those its handler is given (`reach`), and a live closure's (`ClosureSig::cap_tokens`,
    /// recorded where it was built, decision 13692). With `deepest`, the deepest level the
    /// point suspends through, a token whose `with` is inside it moves with the frames and is
    /// left out. One message per token, its first such op.
    pub(in crate::check) fn capturing_ops_failures(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        held: &[(TokenHold, &CapInfo)],
        (doing, deepest): (&str, Option<Level>),
    ) -> Vec<String> {
        let named = (held.iter().map(|(_, c)| *c))
            .chain((ctx.cleanups.iter()).flat_map(|cl| cl.tokens.iter().map(|(_, c)| c)))
            .flat_map(|c| {
                let given = (ctx.scope_caps()).filter(|(_, g)| c.reach.contains_key(&g.uid));
                std::iter::once(c).chain(given.map(|(_, g)| g))
            })
            .map(|t| {
                let n = ctx.cap_name(t.uid).unwrap_or_else(|| t.sig.effect.clone());
                (n, t.uid, t.level, &*t.sig)
            });
        let live = self.live(ctx, flow);
        let captured = (live.iter())
            .filter_map(|&id| ctx.locals[id].closure.as_deref())
            .flat_map(|cs| &cs.cap_tokens)
            .map(|t| (t.name.clone(), t.uid, t.level, &*t.sig));
        let mut uids = BTreeSet::new();
        let mut msgs = Vec::new();
        for (n, uid, level, sig) in named.chain(captured) {
            if !deepest.is_none_or(|l| level <= l) || !uids.insert(uid) {
                continue;
            }
            if let Some((op, what)) = self.capturing_op_crossing(sig) {
                msgs.push(format!(
                    "{doing}, and the suspension state holds `{n}`, whose op `{op}` captures a continuation: its clause runs where the code below its `with` runs, so its {what} crosses between threads, and it is not portable"
                ));
            }
        }
        msgs
    }

    /// The first `once` or `linear` op of `sig` whose parameter or result type is not
    /// portable, with that type as a message names it (R-Migrate clause 11).
    fn capturing_op_crossing(&self, sig: &CapSig) -> Option<(String, String)> {
        (sig.kinds.iter())
            .filter(|(_, k)| matches!(k, Kind::Once | Kind::Linear))
            .filter_map(|(op, _)| self.op_subst(&sig.effect, &sig.args, op))
            .find_map(
                |d| match (d.params.iter()).find(|p| !self.portable(&p.ty)) {
                    Some(p) => Some((d.name.clone(), format!("parameter `{}: {}`", p.name, p.ty))),
                    None if !self.portable(&d.ret) => {
                        Some((d.name.clone(), format!("result `{}`", d.ret)))
                    }
                    None => None,
                },
            )
    }

    /// R-Migrate clauses 11 and 12 for a closure that code elsewhere may run on a moved strand
    /// (a `portable` callback's argument, a closure a callee holds across its migration): each
    /// token it captures, and each its handler is given, has portable capturing ops.
    pub(in crate::check) fn closure_tokens_portable(&self, c: &ClosureSig) -> bool {
        (c.cap_tokens.iter()).all(|t| self.capturing_op_crossing(&t.sig).is_none())
    }

    /// The capability parameter of the unit's own bound that instance `uid` is, if it is one.
    fn cap_param(&self, ctx: &Ctx, uid: usize) -> Option<&'p CapParam> {
        let i = *ctx.cap_index.get(&uid)?;
        self.scope.caps.get(i)
    }

    /// The function this unit checks, if it is one other than the root's, and whether it is
    /// `pub`.
    fn checked_fn(&self) -> Option<(&'p FnDecl, bool)> {
        let Some(Unit::Fn(name)) = self.checking else {
            return None;
        };
        let f = self.idx.fn_decl(name)?;
        (self.scope.root.is_none()).then_some((f, f.public))
    }

    /// R-Migrate at a suspension of `here`: the first capability parameter whose bound admits
    /// the migrating handler it suspends under by saying `migrates`, which the function's row
    /// may narrow. In a private function, written or its effect's default; in a `pub` one, only
    /// a bare atom's, which took it from its effect's default (`Clock`'s), where the rewrite is
    /// the atom with `any`.
    pub(in crate::check) fn admits(&self, ctx: &Ctx, here: &Eff) -> Option<Box<Admits>> {
        let (f, public) = self.checked_fn()?;
        let param = (here.resumes.iter())
            .filter_map(|&u| self.cap_param(ctx, u))
            .find(|p| {
                p.bound.opt_in.contains(&BoundOptIn::Migrates)
                    && (!public || p.bound.span.is_none())
            })?;
        Some(Box::new(Admits {
            function: f.name.clone(),
            param: param.clone(),
            default: public.then_some(BoundOptIn::Migrates),
        }))
    }

    /// R-Spawn in a `pub` function: the capability parameter whose bound says `cross` (its
    /// effect's default, as `Fork`'s, or written), the cause of `cross`, the fact that the child
    /// may start on another thread; the rewrite is the atom with `local`.
    fn admits_cross(&self, ctx: &Ctx, cross: &Fact) -> Option<Box<Admits>> {
        let (f, true) = self.checked_fn()? else {
            return None;
        };
        let param = (cross.iter())
            .find_map(|c| match c {
                Cause::Cap(u, Narrowing::Attr(BoundAttr::Local)) => self.cap_param(ctx, *u),
                Cause::Cap(..) | Cause::Moves(..) | Cause::Iface(_) | Cause::Fixed => None,
            })
            .filter(|p| p.bound.opt_in.contains(&BoundOptIn::Cross))?;
        Some(Box::new(Admits {
            function: f.name.clone(),
            param: param.clone(),
            default: Some(BoundOptIn::Cross),
        }))
    }

    /// Adds to `reached` what each owner released past this point without a `destroy` reaches
    /// (`released_owner`, not live otherwise): its release enters its backings there (R-Owner
    /// clause 7), so a parameter's owner among them is held across the point, its argument the
    /// caller's to check (`holds_params`). A backing in view is left behind for the release.
    /// The state of each `with` of this unit around the point is such an owner when a field's
    /// type releases one (`releases`): every exit of the `with` releases it after the body
    /// (R-With clause 14), as a local's scope end does; so is, in a `finally`, a field of its
    /// own state it still owns, which the exit releases after the `finally` (R-Migrate clause
    /// 5, decision 8290).
    pub(in crate::check) fn released_reach(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        live: &[usize],
        reached: &mut BTreeSet<usize>,
    ) {
        // `live` is `in_scope` filtered (`live`), so one walk beside it tells which are live.
        let mut live = live.iter().peekable();
        for id in ctx.in_scope() {
            let l = &ctx.locals[id];
            let state = matches!(l.kind, LocalKind::SelfField { glue: false, .. })
                && self.may_release(ctx, flow, id);
            if live.next_if_eq(&&id).is_none() && (state || self.released_owner(ctx, flow, id)) {
                reached.extend(flow.reach(flow.origins(id)));
            }
        }
        let withs = (ctx.with_scopes.iter())
            .filter_map(|&d| ctx.scopes.get(d.checked_sub(1)?)?.iter().next())
            .filter_map(|(_, b)| match b {
                Binding::Cap(c) => Some((c.node?, self.idx.handler(c.handler.as_deref()?)?)),
                _ => None,
            });
        for (node, h) in withs {
            if h.fields.iter().any(|f| self.releases(&f.ty)) {
                reached.extend(flow.reach(flow.origins(node)));
            }
        }
    }

    /// What R-Migrate rejects of the state here if the task may move to another thread (the
    /// strict clause of `point_check`): one message per live value, `finally` capture and
    /// token that may not move, each with its notes. `(doing, state, mover)` says what moves
    /// the task, what holds what moves, and the token whose handler alone moves it, with that
    /// migration's fact: that token's own failure is left out when another is reported, and
    /// deferred to the caller where `defer_token_hold` takes it. `held` are the tokens the
    /// state holds (`held_tokens`). What the live values reach is added to `reached`: a
    /// parameter's referent among it is the caller's to check (`holds_params`). With `cbs`, a
    /// live callback parameter is added there instead of rejected: its captures are the
    /// caller's, who knows them.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::check) fn migrate_failures(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (doing, state, mover): (&str, &str, Option<(usize, &Fact)>),
        held: &[(TokenHold, &CapInfo)],
        reached: &mut BTreeSet<usize>,
        mut cbs: Option<&mut BTreeSet<usize>>,
    ) -> Vec<(String, Vec<Note>, Fact)> {
        let mut out = Vec::new();
        let live = self.live(ctx, flow);
        for &id in &live {
            let l = &ctx.locals[id];
            if let Some(cbs) = cbs.as_deref_mut()
                && matches!(l.kind, LocalKind::Var(_))
                && l.closure.is_none()
                && !l.portable_cb
                && matches!(l.ty(), Ty::Fn(..))
            {
                cbs.insert(id);
                continue;
            }
            if let Some((held, why)) = self.migrate_held(ctx, flow, id, reached) {
                let msg = format!("{doing}, and {state} holds {held}");
                out.push((msg, LocalInfo::held_note(l), why));
            }
        }
        self.released_reach(ctx, flow, &live, reached);
        let cleanup = self.cleanup_migrate_failures(ctx, flow, doing, reached);
        out.extend(cleanup.into_iter().map(|(m, why)| (m, Vec::new(), why)));
        let mut tokens = self.token_migrate_failures(ctx, flow, (doing, state), held, reached);
        // The mover's own token, which only its own migration moves: the caller's to check.
        if let Some((m, moves)) = mover
            && let Some((_, c)) = held.iter().find(|(_, c)| c.uid == m)
            && self.defer_token_hold(c, moves)
        {
            tokens.retain(|t| t.0 != m);
        }
        let mover = mover.map(|(m, _)| m);
        let others = !out.is_empty() || tokens.iter().any(|t| Some(t.0) != mover);
        let tokens = tokens
            .into_iter()
            .filter(|t| !(others && Some(t.0) == mover));
        out.extend(tokens.map(|(_, m, why)| (m, Vec::new(), why)));
        out
    }

    /// Why local `id`'s value may not move with the task to another thread here (R-Migrate),
    /// `None` if it may: its type, a closure's captures, or storage it borrows, which its
    /// origins reach (a `&Int` into an `Rc` is not portable, whatever its type says). What it
    /// reaches is added to `reached` when its own value may move.
    pub(in crate::check) fn migrate_held(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        id: usize,
        reached: &mut BTreeSet<usize>,
    ) -> Option<(String, Fact)> {
        let l = &ctx.locals[id];
        if !self.shallow_portable(ctx, id) {
            let mut msg = format!("non-portable `{}: {}`", l.label(), l.ty());
            // A type parameter's values are as portable as its bound says: the fix is there.
            if let Ty::Param(t) = l.ty()
                && tp_lookup(self.scope.tparams.tps(), t).is_some_and(|tp| !tp.bound.portable)
            {
                msg += &format!(": declare `{t}: portable`");
            }
            return Some((msg, self.portable_cause(ctx, id)));
        }
        reached.extend(flow.reach(flow.origins(id)));
        let d = self.non_portable_dep(ctx, flow, flow.origins(id))?;
        let msg = format!(
            "`{}: {}`, which borrows {}",
            l.label(),
            l.ty(),
            ctx.non_portable_storage(d)
        );
        Some((msg, self.portable_cause(ctx, d)))
    }

    /// The fact that local `id`'s own value may not move to another thread (`shallow_portable`
    /// fails): a state's capability bound that is not `shared`, a closure's captures, or a
    /// non-portable abstract answer type.
    pub(in crate::check) fn portable_cause(&self, ctx: &Ctx, id: usize) -> Fact {
        let l = &ctx.locals[id];
        match (l.kind, &l.closure) {
            (LocalKind::State, _) => (ctx.unportable_states(id))
                .flat_map(|c| {
                    let n = if c.sig.portable_state {
                        BoundAttr::Portable
                    } else {
                        BoundAttr::Shared
                    };
                    c.cause(Narrowing::Attr(n))
                })
                .collect(),
            (LocalKind::Instance, _) => (ctx.unportable_instances(id))
                .flat_map(|c| c.cause(Narrowing::Attr(BoundAttr::Portable)))
                .collect(),
            (_, Some(c)) => self.closure_cause(c),
            (_, None) => answer_cause(l.ty(), IfaceStep::AnswerPortable),
        }
    }

    /// The fact that a closure may not move to another thread: its non-portable captures.
    fn closure_cause(&self, c: &ClosureSig) -> Fact {
        let mut f = Fact::new();
        if !c.opaque.is_empty() {
            f.insert(Cause::Fixed);
        }
        for (_, t) in c.captured.iter().filter(|(_, t)| !self.portable(t)) {
            f.extend(answer_cause(t, IfaceStep::AnswerPortable));
        }
        for (_, _, why) in c.cap_sigs.iter().filter(|(_, s, _)| !s.portable_token()) {
            f.extend(held(why));
        }
        held(&f)
    }

    /// The first storage a value holding `origins` borrows, transitively, that may not move to
    /// another thread (R-Migrate, R-Par), or the first handler instance it may enter
    /// whose token may not (R-ShareCap): a region owner's backing (R-Owner), a `Slots` table's
    /// allocator, a captured token's instance (`enters`). A spawned child's tokens are its
    /// identity set instead (`spawn_check`, R-Spawn clause 6).
    pub(in crate::check) fn non_portable_dep(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        origins: &BTreeSet<usize>,
    ) -> Option<usize> {
        self.non_portable_reach(ctx, flow, None, origins)
    }

    /// Adds to `pin` that the callback is handed what `origins` reach, as far as that may not
    /// move: always, or where the values of the type parameters in its type may not. Of storage
    /// that a borrow handed there lends a field or an element of (`lent`), that one's type says
    /// which.
    pub(in crate::check) fn hand_over(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        origins: &BTreeSet<usize>,
        lent: Option<&LoanPlace>,
        pin: &mut Pin,
    ) {
        let reached = flow.reach(origins);
        for d in reached.iter().copied() {
            if !self.stays(ctx, flow, (None, origins, &reached), d) {
                continue;
            }
            let l = &ctx.locals[d];
            let plain = l.closure.is_none()
                && !matches!(
                    l.kind,
                    LocalKind::State | LocalKind::SelfState | LocalKind::Instance
                );
            match plain.then(|| self.portable_but_for(l.ty())).flatten() {
                Some(of) => {
                    let plain = |s: &Step| matches!(s, Step::Field(_)) || is_elements(s);
                    let part = (lent.filter(|p| p.base.contains(&d) && p.path.iter().all(plain)))
                        .and_then(|p| self.ty_at_path(l.ty(), &p.path));
                    pin.handed_of
                        .extend(part.map_or(of, |t| self.unportable_params(&t)));
                }
                None => pin.handed = true,
            }
        }
    }

    /// The type parameters of this code that type `ty`, which may not move, may not move for:
    /// none where it may not whatever they are.
    pub(in crate::check) fn portable_but_for(&self, ty: &Ty) -> Option<BTreeSet<String>> {
        let tps = self.scope.tparams.tps();
        let of = self.unportable_params(ty);
        let filled: Vec<_> = of.iter().map(|t| (t.as_str(), Ty::Int)).collect();
        (!of.is_empty() && self.idx.portable_with(&ty.subst_ty(&filled), tps)).then_some(of)
    }

    /// The type parameters of this code in `ty` whose values may not move.
    pub(in crate::check) fn unportable_params(&self, ty: &Ty) -> BTreeSet<String> {
        fn walk(ty: &Ty, out: &mut BTreeSet<String>) {
            if let Ty::Param(t) = ty {
                out.insert(t.clone());
            }
            for t in ty.children() {
                walk(t, out);
            }
        }
        let mut of = BTreeSet::new();
        walk(ty, &mut of);
        of.retain(|t| !self.portable(&Ty::Param(t.clone())));
        of
    }

    /// `non_portable_dep` for what node `of` depends on (`origins`, its origins): an instance's
    /// fields, a captured local's referents.
    pub(in crate::check) fn non_portable_dep_of(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        of: usize,
    ) -> Option<usize> {
        self.non_portable_reach(ctx, flow, Some(of), flow.origins(of))
    }

    fn non_portable_reach(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        of: Option<usize>,
        origins: &BTreeSet<usize>,
    ) -> Option<usize> {
        let reached = flow.reach(origins);
        (reached.iter().copied()).find(|&o| self.stays(ctx, flow, (of, origins, &reached), o))
    }

    /// Whether node `o` may not move, among what `origins` reach.
    fn stays(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        (of, origins, reached): (Option<usize>, &BTreeSet<usize>, &BTreeSet<usize>),
        o: usize,
    ) -> bool {
        !self.shallow_portable(ctx, o)
            || (ctx.locals[o].kind == LocalKind::Instance
                && ctx.unportable_instances(o).next().is_some()
                && ctx.may_enter(flow, of, origins, reached, o))
    }

    /// Whether local `id`'s own value may move to another thread, apart from what it borrows.
    /// A closure is as portable as what it captures; a callback parameter's captures are
    /// unknown here. A parameter's referent is the caller's storage: the caller checks it,
    /// through the summary (`holds_params`). `self` in a clause is the handler's state; a
    /// handler instance's state node is as portable as its capability says (R-ShareCap).
    pub(in crate::check) fn shallow_portable(&self, ctx: &Ctx, id: usize) -> bool {
        let l = &ctx.locals[id];
        match (l.kind, &l.closure) {
            (LocalKind::Referent, _) => true,
            // A `held` task: R-Spawn checked its captures where it was handed over under a
            // `cross` handler (R-Held clause 6), and a `local` one's runs only on the thread
            // that installs it.
            (LocalKind::Child, _) => true,
            (LocalKind::SelfState, _) => (ctx.clause.iter())
                .flat_map(|c| c.fields.iter())
                .all(|f| self.portable(&f.ty)),
            (LocalKind::State, _) => ctx.unportable_states(id).next().is_none(),
            (_, Some(c)) => self.closure_portable(c),
            (_, None) if matches!(l.ty(), Ty::Fn(..)) => l.portable_cb,
            (_, None) => self.portable(l.ty()),
        }
    }

    /// A closure's captured values and tokens are portable (R-ShareCap); callback parameters'
    /// captures are unknown. What the captures borrow is the closure's origins'. Its tokens'
    /// capturing ops are R-Migrate clause 11's (`capturing_ops_failures`,
    /// `closure_tokens_portable`).
    pub(in crate::check) fn closure_portable(&self, c: &ClosureSig) -> bool {
        c.opaque.is_empty()
            && c.captured.iter().all(|(_, t)| self.portable(t))
            && c.cap_sigs.iter().all(|(_, s, _)| s.portable_token())
    }

    /// R-Migrate at a call whose callee may move the task while it holds what the arguments
    /// `held` borrow (its summary's `holds_params`, each with the fact it migrates by): that
    /// storage moves too, and must be portable. What they reach is recorded, since it may be
    /// this code's own parameters'. An argument `task(i)` is a `held` task of a `cross` op,
    /// which runs on another thread whether or not the clause migrates: its failure blames the
    /// storage before the migration, as R-Spawn's does (R-Held clause 2).
    #[allow(clippy::too_many_arguments)]
    pub(in crate::check) fn held_args_check(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        held: impl IntoIterator<Item = (usize, Fact)>,
        task: impl Fn(usize) -> bool,
        per_arg: &[BTreeSet<usize>],
        span: Span,
        what: &str,
    ) {
        for (i, moves) in held {
            let Some(o) = per_arg.get(i) else { continue };
            if let Some(d) = self.value_moves(ctx, flow, o, &moves) {
                let msg = format!(
                    "{what} may move the task to another thread while it holds argument {}, which borrows {}",
                    i + 1,
                    ctx.non_portable_storage(d)
                );
                let why = self.portable_cause(ctx, d);
                let facts = match task(i) {
                    true => vec![why, moves],
                    false => vec![moves, why],
                };
                self.err_blamed(Rule::Migrate, span, msg, Vec::new(), facts);
            }
        }
    }

    /// The handler state in R-Migrate's suspension state: the `finally` of each enclosing
    /// `with` (pending cleanup) runs after the body, on the thread the task has moved to, with
    /// the fields it reads, what they borrow and the tokens it uses; in a clause, the fields
    /// later code reads. What the state reaches is added to `reached`.
    fn cleanup_migrate_failures(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        what: &str,
        reached: &mut BTreeSet<usize>,
    ) -> Vec<(String, Fact)> {
        let mut out = Vec::new();
        for c in &ctx.cleanups {
            let fin = format!("the `finally` of `{}`, which runs after it", c.handler);
            for f in &c.fields {
                if !self.portable(&f.ty) {
                    let msg = format!(
                        "{what}, and {fin}, reads non-portable `self.{}: {}`",
                        f.name, f.ty
                    );
                    out.push((msg, fixed()));
                }
            }
            if c.reads_state {
                reached.extend(flow.reach(flow.origins(c.node)));
                if let Some(d) = self.non_portable_dep_of(ctx, flow, c.node) {
                    let msg = format!(
                        "{what}, and {fin}, reads the handler's state, which borrows {}",
                        ctx.non_portable_storage(d)
                    );
                    out.push((msg, self.portable_cause(ctx, d)));
                }
            }
            // What its own token's fields borrow is the state read above.
            let own = |t: &CapInfo| t.node == Some(c.node) && t.sig.portable_token();
            for (n, t) in c.tokens.iter().filter(|(_, t)| !own(t)) {
                if let Some((why, fact)) = self.token_unportable(ctx, flow, t, reached) {
                    out.push((
                        format!("{what}, and {fin}, uses capability `{n}`, {why}"),
                        fact,
                    ));
                }
            }
        }
        // A clause's handler state stays where it is; code after this point that reads it
        // does so on the thread the task moved to. `finally` owns its fields as locals.
        if let Some(cl) = &ctx.clause {
            for f in cl.fields.iter() {
                let owned = (ctx.self_fields.as_ref()).is_some_and(|m| m.get(&f.name).is_some());
                let read = self.self_field_read(ctx, &cl.fields, &f.name);
                if !owned && read && !self.portable(&f.ty) {
                    let msg = format!(
                        "{what}, and later code reads non-portable handler state `self.{}: {}`",
                        f.name, f.ty
                    );
                    out.push((msg, fixed()));
                }
            }
            // What the fields read later borrow moves with the task too (`StateMarks::fields`).
            let borrows_read = (cl.fields.iter()).any(|f| {
                self.carries_borrow(&f.ty) && self.self_field_read(ctx, &cl.fields, &f.name)
            });
            if let Some(d) = ctx.self_deps.filter(|_| borrows_read) {
                let deps = BTreeSet::from([d]);
                reached.extend(flow.reach(&deps));
                if let Some(x) = self.non_portable_dep(ctx, flow, &deps) {
                    let msg = format!(
                        "{what}, and later code reads handler state, which borrows {}",
                        ctx.non_portable_storage(x)
                    );
                    out.push((msg, self.portable_cause(ctx, x)));
                }
            }
            // So does an owner a field read later holds: it uses the backing its constructor
            // argument brought there (`StateMarks::owners`, decision 714).
            for (f, b) in cl.fields.iter().zip(&ctx.self_backs) {
                if let Some(b) = *b
                    && self.self_field_read(ctx, &cl.fields, &f.name)
                {
                    reached.insert(b);
                }
            }
        } else if let Some(own) = &ctx.self_fields {
            // Drop glue's `copy` fields are no locals: one that later code reads is held here.
            let read =
                |i: usize| (self.live.self_field(i)).is_some_and(|u| self.live.used(&ctx.live, u));
            for (_, f) in own.copied().iter().filter(|(i, _)| read(*i)) {
                if !self.portable(&f.ty) {
                    let msg = format!(
                        "{what}, and later code reads non-portable `self.{}: {}`",
                        f.name, f.ty
                    );
                    out.push((msg, fixed()));
                }
                if self.carries_borrow(&f.ty) {
                    reached.extend(flow.reach(&ctx.self_deps.into_iter().collect()));
                }
            }
        }
        out
    }

    /// Why token `c` may not move to another thread here (R-ShareCap), with its fact: its
    /// signature makes it affine, or its instance node, whose origins are what its fields have
    /// borrowed, reaches storage that may not move. What that storage reaches is added to
    /// `reached`, as a live value's (a parameter's referent among it is the caller's).
    pub(in crate::check) fn token_unportable(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        c: &CapInfo,
        reached: &mut BTreeSet<usize>,
    ) -> Option<(String, Fact)> {
        if !c.sig.portable_token() {
            let key = c.sig.key();
            // A capability parameter's token is as portable as its bound says: the fix is there.
            let msg = match ctx.cap_index.contains_key(&c.uid) {
                true => format!(
                    "a `{key}` token whose bound does not say `portable`: declare it portable in the row: `{key} portable`, which a handler meets that has no fields or is `shared`, and is given only portable tokens"
                ),
                false => format!("a non-portable `{key}` token ({})", ctx.token_why(c)),
            };
            return Some((msg, c.cause(Narrowing::Attr(BoundAttr::Portable))));
        }
        let node = c.node?;
        reached.extend(flow.reach(flow.origins(node)));
        let d = self.non_portable_dep_of(ctx, flow, node)?;
        let storage = ctx.non_portable_storage(d);
        // A handler with no fields borrows nothing itself: what reaches `d` is a token it is
        // given, whose instance's fields borrow it.
        let given = (ctx.scope_caps())
            .filter(|(_, g)| g.uid != c.uid && c.reach.contains_key(&g.uid))
            .find(|(_, g)| {
                g.node
                    .is_some_and(|n| self.non_portable_dep_of(ctx, flow, n) == Some(d))
            });
        let msg = match given.filter(|_| c.sig.stateless) {
            Some((n, _)) => {
                format!("whose handler is given `{n}`, whose handler's fields borrow {storage}")
            }
            None => format!("whose handler's fields borrow {storage}"),
        };
        Some((msg, self.portable_cause(ctx, d)))
    }

    /// `token_unportable` for a token that goes to another thread because of `moves` (a `Slots`
    /// table, a `portable` bound, `par`): what its instance reaches goes with it, so a
    /// parameter's referent among it is held there (R-Migrate clause 6).
    pub(in crate::check) fn token_moves(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        c: &CapInfo,
        moves: &Fact,
    ) -> Option<(String, Fact)> {
        let mut reached = BTreeSet::new();
        let why = self.token_unportable(ctx, flow, c, &mut reached);
        ctx.mark_migrated(reached, moves);
        why
    }

    /// `non_portable_dep` for a value holding `origins` that goes to another thread because of
    /// `moves` (an argument a callee holds across its migration, a value `par` shares): what it
    /// borrows or may enter goes with it, an owner's backing among it
    /// (R-Owner clause 5), so a parameter's referent among that storage is held there (R-Migrate
    /// clause 6). The one test, with `token_moves`, of every consumer that sends a value away.
    pub(in crate::check) fn value_moves(
        &self,
        ctx: &Ctx,
        flow: &Flow,
        origins: &BTreeSet<usize>,
        moves: &Fact,
    ) -> Option<usize> {
        ctx.mark_migrated(flow.reach(origins), moves);
        self.non_portable_dep(ctx, flow, origins)
    }

    /// In a function's body instance under inferred bounds, a capability parameter `c` whose
    /// non-portable token is held across a migration by `c` alone (`moves`): it fails only
    /// with a supplied capability that both migrates so and has a non-portable token, which
    /// neither `any` nor `portable` says of every capability the call may supply, so the
    /// summary hands it to the caller (`InstSummary::holds_tokens`) instead of narrowing either.
    /// Whether it did.
    pub(in crate::check) fn defer_token_hold(&mut self, c: &CapInfo, moves: &Fact) -> bool {
        let own = |x: &Cause| matches!(x, Cause::Moves(u, _) if *u == c.uid);
        let param = self.unit.as_ref().is_some_and(|us| us.contains(&c.uid));
        let quiet = self.mute == 0 && self.trial.is_none() && self.under.is_empty();
        let Some(holds) = self.token_holds.as_mut().filter(|_| param && quiet) else {
            return false;
        };
        if c.sig.portable_token() || moves.is_empty() || !moves.iter().all(own) {
            return false;
        }
        holds
            .entry(c.uid)
            .or_default()
            .extend(moves.iter().cloned());
        true
    }

    /// In a function's or handler's body instance, capability parameter (or Δ_inst capability)
    /// `c` whose `Free` takes back a frame chunk held across a move of that frame (`moves`,
    /// `frame_hold_check`): whether that `Free` may move is decided by the capability each call
    /// or `with` supplies, so the summary hands it there (`InstSummary::holds_frames`,
    /// `WithFacts::holds_frames`) instead of narrowing `c`, which may be an owner's. `nested`:
    /// the frame is a clause run nested above a driving one, which only a body suspending on
    /// the handler again makes (`suspends_once`). Whether it did.
    pub(in crate::check) fn defer_frame_hold(
        &mut self,
        c: &CapInfo,
        moves: &Fact,
        nested: bool,
    ) -> bool {
        let param = self.unit.as_ref().is_some_and(|us| us.contains(&c.uid));
        let Some(holds) = self.frame_holds.as_mut().filter(|_| param) else {
            return false;
        };
        let hold = holds.entry((c.uid, nested)).or_default();
        hold.extend(moves.iter().cloned());
        true
    }

    /// `holds_frames` at a call or `with` supplying `got`: each frame chunk that moves there
    /// (its fact instantiated by `at`) holds the `Free` of the capability supplied
    /// (`frame_hold_check`). `doing` names the code holding it.
    pub(in crate::check) fn holds_frames_at(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        holds: &BTreeMap<usize, Fact>,
        got: &[&CapInfo],
        at: &dyn Fn(&Self, &Fact) -> Fact,
        (span, doing): (Span, &str),
    ) {
        for (j, why) in holds {
            let moves = at(self, why);
            let Some(&c) = got.get(*j).filter(|_| !moves.is_empty()) else {
                continue;
            };
            let doing = format!(
                "{doing} may move the task to another thread while a frame it runs is a chunk of {}, which takes it back where that frame ends",
                ctx.cap_name(c.uid)
                    .map_or("the capability supplied".to_string(), |n| format!("`{n}`"))
            );
            self.frame_hold_check(ctx, flow, c, &moves, (span, &doing));
        }
    }

    /// R-Migrate clause 2 where `moves` moves a frame that is a chunk of `c` (a clause run a
    /// non-tail drive's loop makes, a callee's on a call-graph cycle, a `dyn` box's;
    /// R-FrameAlloc clauses 5, 6, 8, 12): the chunk goes back through `c`'s
    /// `free` where that frame ends, on the thread it ended on, so that `Free` must be portable
    /// (an owner's is, R-ShareCap clause 2). Blamed on the state first: the code supplying the
    /// frame capability chooses it, and the move is what the frame's code is for (R-Migrate
    /// clause 10). `doing` says what moves the frame.
    pub(in crate::check) fn frame_hold_check(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        c: &CapInfo,
        moves: &Fact,
        (span, doing): (Span, &str),
    ) {
        if ctx.owner_token(c) || self.defer_frame_hold(c, moves, false) {
            return;
        }
        let mut reached = BTreeSet::new();
        let why = self.token_unportable(ctx, flow, c, &mut reached);
        ctx.mark_migrated(reached, moves);
        if let Some((why, fact)) = why {
            let msg = format!("{doing}, {why}");
            let blame = vec![fact, moves.clone()];
            self.err_blamed(Rule::Migrate, span, msg, Vec::new(), blame);
        }
    }

    /// A call's `holds_tokens` fact for capability `c` supplied there, which migrates the task
    /// so (`moves`, non-empty): the token held across it must be portable, as a token held at a
    /// migration point here is (R-Migrate, R-ShareCap), unless that is again the caller's to
    /// check (`defer_token_hold`). `doing` says what moves the task holding it.
    pub(in crate::check) fn token_hold_check(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        c: &CapInfo,
        moves: &Fact,
        (span, doing): (Span, &str),
    ) {
        if self.defer_token_hold(c, moves) {
            return;
        }
        let mut reached = BTreeSet::new();
        let why = self.token_unportable(ctx, flow, c, &mut reached);
        ctx.mark_migrated(reached, moves);
        if let Some((why, fact)) = why {
            let msg = format!("{doing}, {why}");
            self.err_blamed(
                Rule::Migrate,
                span,
                msg,
                Vec::new(),
                vec![moves.clone(), fact],
            );
        }
    }

    /// Each token `state` holds (`held`) must be portable when the task may move (R-Migrate,
    /// R-ShareCap). By the token's uid.
    pub(in crate::check) fn token_migrate_failures(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        (what, state): (&str, &str),
        held: &[(TokenHold, &CapInfo)],
        reached: &mut BTreeSet<usize>,
    ) -> Vec<(usize, String, Fact)> {
        let mut out = Vec::new();
        for (how, c) in held {
            if let Some((why, fact)) = self.token_unportable(ctx, flow, c, reached) {
                let n = how.describe(ctx);
                out.push((c.uid, format!("{what}, and {state} holds {n}, {why}"), fact));
            }
        }
        out
    }

    /// After R-Migrate at a migration point `at`, which `doing` describes and which migrates
    /// because of `moves`: every token in scope that may not move there (`token_unportable`,
    /// by its signature or by what its handler's fields borrow) and that the suspension state
    /// does not hold (`held`, a pending `finally`'s) is left behind on this path, for
    /// `stale_use` to reject where later code uses it. With `calls`, the point is a call of
    /// those callback parameters and migrates only if one of them does.
    pub(in crate::check) fn leave_behind(
        &mut self,
        ctx: &Ctx,
        flow: &mut Flow,
        (at, doing): (Span, &str),
        held: &[(TokenHold, &CapInfo)],
        calls: &VecSet<String>,
        moves: &Fact,
    ) {
        let mut kept: BTreeSet<usize> = held.iter().map(|h| h.1.uid).collect();
        for c in &ctx.cleanups {
            kept.extend(c.tokens.iter().map(|t| t.1.uid));
        }
        let mut left = BTreeMap::new();
        for (n, c) in ctx.scoped_caps() {
            if kept.contains(&c.uid) || left.contains_key(&c.uid) {
                continue;
            }
            // What a token left behind reaches is not held: it moves nothing.
            let Some((unportable, why)) = self.token_unportable(ctx, flow, c, &mut BTreeSet::new())
            else {
                continue;
            };
            left.insert(
                c.uid,
                Stale {
                    at,
                    doing: doing.to_string(),
                    name: n.to_string(),
                    unportable,
                    calls: calls.clone(),
                    why: (moves.clone(), why),
                },
            );
        }
        join_stale(&mut flow.stale, &left);
    }

    /// A use, at `span`, of the capabilities `uids` (`how` names it): one a migration point on
    /// this path left behind is used on the thread the task moved to. R-Migrate is reported
    /// at that point, as for a token it holds, blamed as there; after a callback call, it goes
    /// in the callback's pin, for the caller that supplies a migrating callback.
    pub(in crate::check) fn stale_use(
        &mut self,
        ctx: &mut Ctx,
        flow: &Flow,
        uids: impl IntoIterator<Item = usize>,
        span: Span,
        how: &str,
    ) {
        for uid in uids {
            let Some(s) = flow.stale.get(&uid) else {
                continue;
            };
            let msg = format!(
                "{}, and later code uses capability `{}`, {}",
                s.doing, s.name, s.unportable
            );
            if s.calls.is_empty() {
                let note = Note {
                    span,
                    msg: format!("{how} uses `{}` here", s.name),
                    surface: None,
                };
                let blame = vec![s.why.0.clone(), s.why.1.clone()];
                self.err_blamed(Rule::Migrate, s.at, msg, vec![note], blame);
            } else {
                let pin = Pin {
                    why: vec![(s.at, msg, s.why.1.clone())],
                    ..Pin::default()
                };
                ctx.pin_callbacks(&s.calls, &pin);
            }
        }
    }

    /// R-Spawn for a closure that starts on another thread: its captures move there, with what
    /// they borrow (`origins`, the closure value's). Each failure also needs `cross`, the fact
    /// that the child may start on another thread. A parameter's referent among what moves is
    /// the caller's to check (`holds_params`, R-Migrate). `runs` says whether it runs once
    /// beside this code or may run on several threads at once, and a held task's failures blame
    /// the capture before `cross` (`Runs::Task`).
    #[allow(clippy::too_many_arguments)]
    pub(in crate::check) fn spawn_check(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        c: &ClosureSig,
        origins: &BTreeSet<usize>,
        span: Span,
        cross: &Fact,
        runs: Runs,
    ) {
        ctx.mark_migrated(flow.reach(origins), cross);
        let admits = self.admits_cross(ctx, cross);
        let fail = |me: &mut Self, msg: String, why: Fact| {
            let facts = match runs {
                Runs::Task => vec![why, cross.clone()],
                Runs::Shared => vec![cross.clone(), why],
            };
            let d = me.err_blamed(Rule::Spawn, span, msg, Vec::new(), facts);
            if let Some(d) = d.and_then(|i| me.diags.get_mut(i))
                && d.admits.is_none()
            {
                d.admits.clone_from(&admits);
            }
        };
        for (n, t) in &c.captured {
            if !self.portable(t) {
                let msg = format!(
                    "the child may start on another thread, and it captures non-portable `{n}: {t}`"
                );
                fail(self, msg, answer_cause(t, IfaceStep::AnswerPortable));
            }
        }
        for n in &c.opaque {
            let msg = format!(
                "the child may start on another thread, and it captures callback `{n}`, whose captures are unknown here"
            );
            fail(self, msg, fixed());
        }
        // The child's identity set is its code's own record of what it runs: the instances it
        // enters (`Eff::caps`, as `cap_sigs`) and the owner backings its allocations run
        // (`Eff::backs`), whatever value carried the owner in (clause 6).
        for (n, s, why) in &c.cap_sigs {
            if !s.portable_token() {
                let msg = format!(
                    "the child may start on another thread, and it captures `{n}`, a non-portable `{}` token ({})",
                    s.effect,
                    s.unportable_why(None)
                );
                fail(self, msg, held(why));
            }
        }
        for (n, b) in ctx.scope_caps() {
            let named = || c.cap_sigs.iter().any(|(m, ..)| m == n);
            if !c.eff.backs.contains(&b.uid) || b.sig.portable_token() || named() {
                continue;
            }
            let msg = format!(
                "the child may start on another thread, and it runs the backing `{n}` of an owner it uses, a non-portable `{}` token ({})",
                b.sig.effect,
                b.sig.unportable_why(None)
            );
            let why = held(&b.cause(Narrowing::Attr(BoundAttr::Portable)));
            fail(self, msg, why);
        }
        // A captured borrow is portable by type, but what it points into moves with it. Its
        // tokens are the identity set's: what its origins reach is judged as storage only.
        let mut reported = BTreeSet::new();
        for &o in origins {
            let Some(d) = flow.reach(flow.origins(o)).into_iter().find(|&x| {
                ctx.locals[x].kind != LocalKind::Instance && !self.shallow_portable(ctx, x)
            }) else {
                continue;
            };
            if reported.insert(d) {
                let why = self.portable_cause(ctx, d);
                let l = &ctx.locals[o];
                let msg = format!(
                    "the child may start on another thread, and it captures `{}`, which borrows {}",
                    l.label(),
                    ctx.non_portable_storage(d)
                );
                fail(self, msg, why);
            }
        }
        // The handler state of this code (a clause's, `finally`'s, drop glue's `self`) is
        // storage too: a child that names `self`, or holds a borrow of it, shares it with this
        // code, which may hold and write it meanwhile (R-SharedState).
        if ctx
            .self_state
            .is_some_and(|s| flow.reach(origins).contains(&s))
        {
            let glue = [Reason::bare(
                "which drop glue holds and may write meanwhile".into(),
            )];
            let whys = ctx.clause.as_ref().map_or(&glue[..], |cl| &cl.unshared[..]);
            for why in whys {
                let msg = format!(
                    "the child may start on another thread, and it reads `self`, {}: a data race",
                    why.msg
                );
                let facts = vec![cross.clone(), fixed()];
                self.err_blamed(Rule::Spawn, span, msg, why.notes.clone(), facts);
            }
        }
        // OxCaml-style contention: by-reference captures are shared with the parent and with
        // siblings, so a child on another thread may only read them.
        let written: BTreeSet<&str> = c.writes.iter().map(|w| ctx.write_name(*w)).collect();
        if !written.is_empty() {
            let names: Vec<String> = written.iter().map(|n| format!("`{n}`")).collect();
            let msg = format!(
                "the child may start on another thread, and it writes captured {}, which the parent and its siblings share: a data race",
                names.join(", ")
            );
            fail(self, msg, fixed());
        }
        for (n, t) in &c.captured {
            // A capture later code never names is a child's alone: the parent leaves it be, and
            // a `held` literal's copy capture is its own (R-Held clause 4): the copy's record
            // holds what it reaches (`task_copy`), so a later re-point of the local reaches no
            // task. A `portable` callback shares it with its own runs on other threads. A child
            // of a `par` branch is the branch's code wherever it runs (R-Par clause 5).
            let shared = match (runs, ctx.lookup(n)) {
                (Runs::Shared, _) => true,
                (Runs::Task, Some(&Binding::Local(id)))
                    if matches!(ctx.locals[id].kind, LocalKind::Var(_))
                        && self.local_is_copy(&ctx.locals[id]) =>
                {
                    false
                }
                (Runs::Task, Some(&Binding::Local(id))) => self.live_later(ctx, &ctx.locals[id]),
                (Runs::Task, Some(Binding::Cap(_) | Binding::Region(_)) | None) => true,
            };
            if self.has_mut_borrow(t)
                && !written.contains(n.as_str())
                && shared
                && !self.lends_locked(t)
            {
                let more = self.owns_instead([t]);
                let msg = match runs {
                    Runs::Task => format!(
                        "the child may start on another thread, and it captures `{n}: {t}`, an exclusive borrow it may write through: a data race{more}"
                    ),
                    Runs::Shared => format!(
                        "a `portable` callback may run on several threads at once, and it captures `{n}: {t}`, an exclusive borrow it may write through: a data race{more}"
                    ),
                };
                fail(self, msg, fixed());
            }
        }
    }

    /// R-Spawn for a `fn` value given by name: a let-bound closure is checked by its captures, a
    /// callback parameter only if its clause received it as a `held` or `portable` one.
    pub(in crate::check) fn spawn_check_local(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        id: usize,
        span: Span,
        (cross, runs): (&Fact, Runs),
    ) {
        let l = &ctx.locals[id];
        if let Some(c) = &l.closure {
            self.spawn_check(ctx, flow, c, flow.origins(id), span, cross, runs);
        } else if !l.portable_cb {
            let msg = format!(
                "the child may start on another thread, and callback `{}`'s captures are unknown here",
                l.label()
            );
            self.err_blamed(Rule::Spawn, span, msg, Vec::new(), vec![cross.clone()]);
        }
    }
}
