//! One body check per unit (`check_unit`): a function's body under its bounds, a handler's
//! clauses and `finally`, a drop glue's body, and the bounds each is checked under (`pub`,
//! root, foreign, comptime) with the residual atoms it may not leave. Above the walk.

use super::*;
use crate::check::holders::PosKind;
use calls::atom_list;
use carrier::{Extent, Handed, Held, Run};

impl<'p> Checker<'p> {
    /// Forgets what the previous check left, so that an instance check depends only on its
    /// unit, the program's declarations and its `View` (`memo`).
    pub(in crate::check) fn begin_unit(&mut self) {
        self.diags.clear();
        self.residual.clear();
        self.ground_sites.clear();
        self.literals = Literals::default();
        self.seen.clear();
        self.loan_reports.clear();
        self.mute = 0;
        self.answer_hint = None;
        self.region_names.clear();
        self.next_uid = 0;
        self.supplied.clear();
        self.abort_tys.clear();
        self.handed.clear();
        self.unit = None;
        self.token_holds = None;
        self.frame_holds = None;
        self.abort_holds = None;
        self.cb_abort_holds = None;
        self.beside_tasks.clear();
        self.scope = UnitScope::default();
        self.reflect = reflect::ReflectScope::default();
        self.loop_frames.clear();
        self.loop_runs.clear();
        self.closure_bodies.clear();
        self.viewed.get_mut().clear();
    }

    /// The check of `unit`'s body instance (R-Bound): its summary. Its diagnostics are left in
    /// `diags`, what it read in `view`.
    pub(in crate::check) fn check_unit(&mut self, unit: Unit<'p>) -> InstSummary {
        self.checking = Some(unit);
        match unit {
            Unit::Fn(n) | Unit::Extern(n) => {
                self.check_fn_unit(self.idx.callee(n).expect("instantiated callee"))
            }
            Unit::Drop(n) => {
                let s = self.idx.struct_decl(n).expect("instantiated drop glue");
                self.check_drop_unit(s, s.drop.as_ref().expect("instantiated drop glue"))
            }
            Unit::Handler(n) => {
                self.check_handler_unit(self.idx.handler(n).expect("instantiated handler"))
            }
            Unit::Const(n) => {
                let c = self.idx.const_decl(n).expect("instantiated const");
                // An initialiser has no type parameters, so no `drops` bound names its caps.
                self.scope = UnitScope::default();
                self.check_fn_body(Callee::of_const(c), &self.comptime_bounds(c))
            }
        }
    }

    /// Where `unit` is declared: its body instance is named there.
    pub(in crate::check) fn decl_span(&self, unit: Unit<'p>) -> Span {
        match unit {
            Unit::Fn(n) | Unit::Extern(n) => self.idx.callee(n).map(|f| f.span),
            Unit::Handler(n) => self.idx.handler(n).map(|h| h.span),
            Unit::Drop(n) => self.idx.struct_decl(n).map(|s| s.span),
            Unit::Const(n) => self.idx.const_decl(n).map(|c| c.span),
        }
        .expect("a declared unit")
    }

    /// `s`'s drop glue checked once, under bounds inferred from its body alone (R-Bound). B₀ is
    /// the declared bound: the body's A edges are R-DropRow, blamed so inference narrows only
    /// the ops they come from, and a `once` op under `shield` takes none (R-DropRow clause 5).
    fn check_drop_unit(&mut self, s: &'p StructDecl, drop: &'p DropDecl) -> InstSummary {
        let kept = crate::check::facts::kept_tparams(&self.idx, &drop.caps, &s.tparams);
        self.scope = UnitScope::glue_scope(s, drop, &kept);
        if drop.caps.is_empty() {
            return self.check_drop_body(s, drop, &[]);
        }
        let start = UnitBounds::new(self.start_bounds(&drop.caps, None, false));
        let (b, summary) = self.infer(start, &drop.caps, false, |c, b| {
            c.check_drop_body(s, drop, &b.caps)
        });
        InstSummary {
            bounds: b.caps,
            why: b.why,
            ..summary
        }
    }

    /// Checks the instance of `f` for `bounds`; returns what its callers see.
    fn check_fn_body(&mut self, f: Callee<'p>, bounds: &[CapBound]) -> InstSummary {
        self.cb_abort_holds = Some(BTreeMap::new());
        self.scope.root = match f.unit {
            Unit::Fn(_) if f.root => Some(prelude::HEAP),
            Unit::Const(_) => Some(prelude::CT),
            Unit::Fn(_) | Unit::Extern(_) | Unit::Handler(_) | Unit::Drop(_) => None,
        };
        self.scope.rparam_ids = self.region_param_ids(f.tparams);
        let caps_with_sig = self.body_caps(f.caps, bounds);
        let (mut ctx, mut flow) = self.new_ctx(caps_with_sig);
        let (cap_uids, cap_nodes) = self.bind_cap_params(&mut ctx, &mut flow);
        ctx.outer_nodes = cap_nodes.iter().flat_map(|&(n, s)| [n, s]).collect();
        ctx.cap_index = cap_uids.iter().enumerate().map(|(i, &u)| (u, i)).collect();
        ctx.unit_caps = Rc::new(cap_uids.iter().copied().collect());
        ctx.scopes.push(Scope::default());
        let mut param_ids = BTreeSet::new();
        // The signature's regions as the body names them: an owner parameter's binder identity
        // (or a borrowing parameter's spelling, or a region parameter's binder identity) ↦ the parameter that names it.
        let mut sig_regions =
            BTreeMap::from([AMBIENT, prelude::HEAP].map(|r| (r.to_string(), r.to_string())));
        for (tp_name, rid) in &self.scope.rparam_ids {
            sig_regions.insert(rid.clone(), tp_name.clone());
        }
        let mut param_refs = Vec::new();
        let mut param_ref_map: BTreeMap<String, usize> = BTreeMap::new();
        let mut held_nodes = Vec::new();
        let mut received = Vec::with_capacity(f.params.len());
        // A signature's binders scope over all of it: each parameter that is or borrows an
        // owner binds its region before any of its types is resolved (R-Home clause 12): the
        // region its type's brand names where it writes a region parameter or `_` (the region a
        // call pairs with the owner passed, clause 6), else one of its own.
        let amb = self.ambient_reg();
        let brands: Vec<Option<RegionId>> = (f.params.iter())
            .map(|p| match p.ty.owner_brand() {
                Some(b) if b == AMBIENT || b == CALLER => Some(RegionId::named(amb)),
                Some(b) => self.scope.rparam_ids.get(b).map(|r| RegionId::named(r)),
                None => None,
            })
            .collect();
        let regions: Vec<Option<RegionId>> = (f.params.iter().zip(&brands))
            .map(|(p, b)| {
                binds_region(&p.ty).then(|| {
                    b.clone()
                        .unwrap_or_else(|| self.fresh_region(&ctx, &p.name))
                })
            })
            .collect();
        let binders = (f.params.iter().zip(&regions)).filter_map(|(p, r)| {
            let r = r.as_ref()?.name().to_string();
            Some((p.name.clone(), Binding::Region(r)))
        });
        ctx.scopes.push(binders.collect());
        let ptys: Vec<Ty> = (f.params.iter())
            .map(|p| self.written_regions(&ctx, &p.ty, p.ty_span))
            .collect();
        let mut f_ret = self.written_regions(&ctx, f.ret, f.ret_span);
        ctx.scopes.pop();
        for (((p, pty), region), brand) in f.params.iter().zip(ptys).zip(regions).zip(&brands) {
            if let Ty::Fn(..) = p.ty {
                ctx.callbacks.insert(p.name.clone(), Edges::ALL);
            }
            // A region the parameter's brand names keeps that name in what the body says, as
            // its types do: a summary naming `r` beside a type naming `r` names one region.
            if let Some(r) = region.as_ref().filter(|_| brand.is_none()) {
                sig_regions.insert(r.name().to_string(), p.name.clone());
            }
            let (id, r) = self.declare_param(&mut ctx, &mut flow, (&p.name, region), pty, p.span);
            received.push(r);
            if ctx.callbacks.contains_key(&p.name) {
                ctx.locals[id].callback = Some(p.name.clone());
            }
            param_ids.insert(id);
            if id + 1 < ctx.locals.len() {
                param_ref_map.insert(p.name.clone(), id + 1);
            }
            // A callback parameter is held as itself unless declared `portable`: the caller
            // knows its captures (a portable one's were checked at the call site).
            held_nodes.push(match &p.ty {
                Ty::Fn(cb) if !cb.portable => id..ctx.locals.len(),
                _ => id + 1..ctx.locals.len(),
            });
            // What a portable one captures is still storage of the caller's, which a task
            // calling it depends on (R-Held clause 5): a node standing for it, the callback's
            // origin, that `inside(g)` names (R-Bound's lifetime row).
            if matches!(&p.ty, Ty::Fn(cb) if cb.portable) {
                let n = ctx.locals.len();
                let node = LocalInfo::node(p.name.clone(), LocalKind::Referent, ctx.level);
                ctx.locals.push(node.with_ty(Ty::Unit));
                flow.set(n, true);
                flow.add_origins(&ctx.locals, id, [n]);
            }
            param_refs.push(id + 1..ctx.locals.len());
        }
        // Whether a result a type parameter types holds a borrow a parameter is or a value read
        // out of what it points to (R-Store clause 19).
        let mut lent: Vec<(usize, usize)> = Vec::new();
        if self.idx.carries_borrow(f.ret) && !self.borrows_concretely(f.ret) {
            for (j, (p, r)) in f.params.iter().zip(&received).enumerate() {
                let Some(&Binding::Local(id)) = ctx.lookup(&p.name) else {
                    continue;
                };
                if self.lends(&p.ty) && !r.nodes.is_empty() {
                    let n = ctx.locals.len();
                    let mark = LocalInfo::node(p.name.clone(), LocalKind::Lent, ctx.level);
                    ctx.locals.push(mark);
                    flow.set(n, true);
                    flow.add_origins(&ctx.locals, id, [n]);
                    lent.push((j, n));
                }
            }
        }
        ctx.bind_inside((f.caps, bounds, &cap_nodes), (f.params, &param_refs));
        // A result lending a parameter's owner carries its brand (R-Owner).
        if let Some(i) = super::calls::lent_owner(f.params, f.ret)
            && let Some(&Binding::Local(id)) = ctx.lookup(&f.params[i].name)
            && let Some(r) = &ctx.locals[id].region
        {
            f_ret = f_ret.branded(r.name());
        }
        let out_params: BTreeSet<usize> = (param_ids.iter())
            .filter(|&&id| self.local_has_mut_borrow(&ctx.locals[id]))
            .copied()
            .collect();
        // `param_ids` ascends in parameter order, as `param_refs` does.
        ctx.out_referents = (param_ids.iter().zip(&param_refs))
            .filter(|(id, _)| out_params.contains(id))
            .flat_map(|(&id, refs)| refs.clone().map(move |r| (r, id)))
            .collect();
        ctx.out_params = Some((f.body.id, out_params));
        ctx.ret_ty = Some(f_ret.clone());
        ctx.body_scope = ctx.scopes.len();
        // What the arguments already referred to: storage that outlives the call.
        ctx.referents = (param_ids.iter())
            .flat_map(|&id| flow.reach(flow.origins(id)))
            .collect();
        self.assume_entry_facts(&mut ctx, &mut flow, &f);
        ctx.init_out_params(&mut flow, &f);
        ctx.param_foots = (f.params.iter().enumerate())
            .filter_map(|(index, p)| {
                let Some(&Binding::Local(local)) = ctx.lookup(&p.name) else {
                    return None;
                };
                self.param_foot(&ctx, &flow, (index, local))
            })
            .collect();
        // Only a body with `&mut` parameters has footprints to name a slot in.
        ctx.fixed_params = (f.params.iter().enumerate())
            .filter(|_| !ctx.param_foots.is_empty())
            .filter_map(|(index, p)| {
                let Some(&Binding::Local(local)) = ctx.lookup(&p.name) else {
                    return None;
                };
                let written = |e: &Expr| match &e.kind {
                    ExprKind::Assign(place, _) | ExprKind::Borrow(Mutability::Mut, place) => {
                        matches!(&place.kind, ExprKind::Var(x) if *x == p.name)
                    }
                    ExprKind::Match {
                        mode: MatchMode::Borrow(Mutability::Mut),
                        scrutinee,
                        ..
                    } => {
                        matches!(&scrutinee.kind, ExprKind::Var(x) if *x == p.name)
                    }
                    _ => false,
                };
                (factstate::int_range(ctx.locals[local].ty()).is_some()
                    && !walk::any_expr(f.body, written))
                .then(|| (local, (index, p.name.as_str().into())))
            })
            .collect();
        let mut body = self.check_block_typed(&mut ctx, &mut flow, f.body, Some(&f_ret));
        self.expect_ty(&f_ret, &body.ty, f.body.span);
        let tail_at = f.body.tail.as_ref().map_or(f.body.end, |t| t.span);
        let fname = format!("`{}`", f.name);
        // A result declaring no origins may borrow from every parameter: each caller ties it to
        // its own node of the shape each borrowed argument points to (R-ShapeStable clauses
        // 6–7), as for a declared one.
        let tied: BTreeSet<usize> = if f.ret.declared_origins().is_some() {
            BTreeSet::new()
        } else {
            (param_ids.iter())
                .filter(|&&p| matches!(ctx.locals[p].ty(), Ty::Borrow(..)))
                .flat_map(|&p| ctx.reach_shapes(&flow, flow.origins(p)))
                .collect()
        };
        self.result_loans(&ctx, &flow, (&body.ty, &body.origins), &fname, tail_at);
        if let Some((rf, vals)) = flow.exits.remove(&(OUTER, false)) {
            self.release_at_returns(&mut ctx, &rf, &vals);
            for v in vals {
                body.ty = join_ty(&body.ty, &v.ty).unwrap_or(body.ty);
                body.origins.extend(v.origins.iter().copied());
                self.result_loans(&ctx, &rf, (&v.ty, &v.origins), &fname, v.val_span);
                let refused = self.check_declared_ret_origins(
                    &ctx,
                    &flow,
                    f.ret,
                    &param_ref_map,
                    None,
                    &v.origins,
                    v.val_span,
                    &fname,
                    Rule::Escape,
                );
                self.result_escape(
                    &ctx,
                    &flow,
                    &param_ids,
                    &v.origins,
                    &[(&f_ret, f.ret_span), (&v.ty, v.val_span)],
                    v.val_span,
                    &fname,
                    &(&tied | &refused),
                );
            }
            self.absorb(&mut ctx, &mut flow, rf, f.body.span);
        }
        self.init_out_exit(&ctx, &flow, &f, f.body.end);
        // A store through an exclusive borrow lands in the caller's storage: it may not keep a
        // borrow of anything this call owns (R-Store), whether the call returns or aborts.
        // What it reaches counts, through the referents a callee may have stored into.
        debug_assert!(
            flow.unwinding.is_empty(),
            "an abort path stopped past its `with`"
        );
        // An abort leaving `main` runs the exits of the root's installations of its foreign
        // effects (W-Root clause 6): handlers with no state whose `finally`, checked once, takes
        // no edge (clause 7), after the abort ended all of `main` (R-Edge at its point).
        if f.root
            && flow.aborted.contains_key(&OUTER)
            && (f.caps.iter()).any(|cp| {
                self.idx
                    .foreign_handler(&cp.effect, Foreign::Link)
                    .is_some()
            })
        {
            self.visit(Edge::RootFinally);
        }
        // Only on an abort path does a store need the A edges that lead there.
        let exits: Vec<(&Flow, Fact)> = std::iter::once((&flow, fixed()))
            .chain((flow.aborted.get(&OUTER)).map(|st| (st, held(&st.abort_why))))
            .collect();
        let mut handed = flow.reach(&body.origins);
        let returned = (lent.iter())
            .filter(|(_, n)| handed.contains(n))
            .map(|&(j, _)| j)
            .collect();
        // `param_ids` ascends in parameter order, as `received` does.
        let left: Vec<(usize, &entry::Received, Span)> = (param_ids.iter().zip(&received))
            .zip(f.params)
            .map(|((&id, r), p)| (id, r, p.span))
            .collect();
        let left = self.leave_unit(&ctx, &exits, entry::Leave::Fn(f.name), &left);
        // Unsafe code may have made a borrow no origin follows.
        let mut gains: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        let mut unstored = BTreeSet::new();
        let nodes = || (param_ids.iter().zip(&received)).enumerate();
        // A value of one of these is stored in by code this body hands it to, which it does not
        // see (`unseen_store`).
        let elsewhere = crate::check::facts::met_tparams(&self.idx, &f).seen;
        for (id, reached) in left.reached {
            let reached: BTreeSet<usize> = reached.into_iter().flatten().collect();
            let at = nodes().find(|(_, (x, _))| **x == id).map(|(i, _)| i);
            if let Some(i) = at.filter(|_| ctx.unsafe_code.is_none()) {
                let ty = &f.params[i].ty;
                let plain = self.idx.plain_through_shared(ty);
                let mut named = Vec::new();
                crate::check::tywalk::ty_params(ty, &mut named);
                let own = !named.iter().any(|n| elsewhere.contains(n));
                // Storage past a handle or in a mutex is not the parameter's own to record.
                let seen = plain
                    || own
                        && (self.holder_positions(ty).list.iter())
                            .all(|h| h.kind == PosKind::Mut && h.handle.is_none());
                let (_, r) = nodes().nth(i).expect("a parameter's own row");
                let within = ctx.stores_within(&exits, id, &r.1.nodes.clone().collect());
                // Code that is handed what lies past a handle stores there unseen.
                if own
                    && !within
                    && (self.holder_positions(ty).list.iter()).all(|h| h.handle.is_none())
                {
                    unstored.insert(i);
                }
                let of = |(x, r): (&usize, &entry::Received)| {
                    reached.contains(x) || r.nodes.clone().any(|n| reached.contains(&n))
                };
                let from = nodes().filter(|&(j, p)| match j == i {
                    true => !seen || within,
                    false => !plain || of(p),
                });
                gains.insert(i, from.map(|(j, _)| j).collect());
            }
            handed.extend(reached);
        }
        let borrows_caps = (cap_nodes.iter().enumerate())
            .filter(|(_, (_, s))| handed.contains(s))
            .map(|(i, _)| i)
            .collect();
        let holds_caps = (cap_nodes.iter().enumerate())
            .filter(|(_, (n, s))| handed.contains(n) && !handed.contains(s))
            .map(|(i, _)| i)
            .collect();
        if let Unit::Fn(_) = f.unit {
            self.address_read(&fname, (f.ret, f.ret_span), f.params, f.body);
        }
        // Block locals were reported by the body; what remains is a parameter's.
        let refused = self.check_declared_ret_origins(
            &ctx,
            &flow,
            f.ret,
            &param_ref_map,
            None,
            &body.origins,
            tail_at,
            &fname,
            Rule::Escape,
        );
        self.result_escape(
            &ctx,
            &flow,
            &param_ids,
            &body.origins,
            &[(&f_ret, f.ret_span), (&body.ty, tail_at)],
            tail_at,
            &fname,
            &(&tied | &refused),
        );
        let mut eff = body.eff;
        eff.join(self.end_scope(&mut ctx, &mut flow, (Point::End(f.body.id), f.body.end)));
        if let Unit::Fn(_) = f.unit {
            self.unused_caps(super::unused::Owner::Fn(Box::new(f)), &cap_uids);
        }
        eff.join(self.reserved_eff(&ctx, f.caps));
        let residual = eff.names();
        if let Some(b) = f.bound {
            self.check_residual(f, b, &residual, &eff);
        }
        self.residual = residual;
        let index = |u: &usize| ctx.cap_index.get(u).copied();
        // The storage behind a type parameter is the caller's, as a region parameter's is.
        let exported = |g: &Storage| match g {
            Storage::Region(r) => sig_regions.get(r).cloned().map(Storage::Region),
            Storage::Allocator(r) => sig_regions.get(r).cloned().map(Storage::Allocator),
            Storage::Param(t) => Some(Storage::Param(t.clone())),
        };
        let mut envs = Vec::new();
        for p in f.params {
            let Ty::Fn(cb) = &p.ty else {
                envs.push(None);
                continue;
            };
            // An envelope that leaves its edges unconstrained declares none: they are inferred
            // (R-Envelope-Decl), as its names and ground atoms are written.
            let declared = (cb.limit.as_ref())
                .map(|b| self.idx.resolve_bound(b).edges)
                .filter(|e| *e != Edges::ALL);
            let inferred = ctx.callbacks.get(&p.name).copied().unwrap_or(Edges::ALL);
            match declared {
                Some(d) if !d.subset(inferred) => self.err(
                    Rule::Envelope,
                    p.span,
                    format!("`{}` declares envelope {d} for `{}`, but R-Edge admits only {inferred} at its calls: {}", f.name, p.name, eff::to_admit(inferred, "here")),
                ),
                None if f.public && !(inferred.a && inferred.s) => self.err(
                    Rule::EnvelopeDecl,
                    p.span,
                    format!("pub `{}` must declare the envelope of `{}`: its inferred envelope {inferred} does not include {{A, S}}", f.name, p.name),
                ),
                _ => {}
            }
            let given = (eff.given.iter())
                .filter(|(g, ..)| *g == p.name)
                .map(|(_, i, u)| (*i, u.as_ref().and_then(index)))
                .collect();
            // What the body holds across its calls of the callback: referents and callbacks.
            let pin = ctx.pins.remove(&p.name).unwrap_or_default();
            let holds = (held_nodes.iter().enumerate())
                .filter(|(_, r)| (*r).clone().any(|n| pin.nodes.contains(&n)))
                .map(|(i, _)| i)
                .collect();
            envs.push(Some(CallbackSummary {
                env: declared.unwrap_or(inferred),
                given,
                pinned: (pin.why.into_iter())
                    .map(|(at, msg, why)| (at, msg, param_fact(&why, &cap_uids)))
                    .collect(),
                holds,
                handed: pin.handed,
                handed_of: pin.handed_of,
                locked: pin.locked,
                aborts_held: (self.cb_abort_holds.as_mut())
                    .and_then(|h| h.remove(&p.name))
                    .map_or_else(Fact::new, |why| param_fact(&why, &cap_uids)),
                tasks: pin.tasks.iter().filter_map(index).collect(),
                task_local: pin.task_local,
                cleanup_on: (eff.cleanup_handed.iter())
                    .filter(|(g, ..)| *g == p.name)
                    .filter_map(|(_, i, u)| Some((*i, index(u)?)))
                    .collect(),
                in_cleanup: eff.cleanup_calls.contains(&p.name),
                quiet: pin.quiet,
                given_puts: pin.puts.iter().filter_map(exported).collect(),
            }));
        }
        let kept = export_kept(&eff.kept, index);
        let cleanup_on = eff.cleanup_on.iter().filter_map(index).collect();
        // A region the body binds itself is gone by the time the caller could read through it.
        let gets = (eff.gets.iter())
            .filter_map(|g| sig_regions.get(g).cloned())
            .collect();
        let puts = ctx.region_writes.iter().filter_map(exported).collect();
        let states = cap_uids.iter().zip(&cap_nodes).map(|(&u, n)| (u, n.1));
        eff.loans.caps.union(ctx.lent_loans(states));
        let mut loans = export_loans(&eff.loans, &cap_uids, |g| {
            f.params.iter().any(|p| &p.name == g)
        });
        // Loans held where the backing of an owner a parameter brings runs, which only the
        // caller sees (R-Loan clause 12).
        for (p, r) in f.params.iter().zip(&param_refs) {
            for &(u, x) in &ctx.marks_of(r.clone()).backed_loans {
                if let Some(a) = index(&u) {
                    loans
                        .calls
                        .insert((a, LoanSite::Backing(p.name.clone()), x.at_backing()));
                }
            }
        }
        let aborts = abort_facts(&eff, &cap_uids);
        let pauses = pause_ops(&eff, &cap_uids, bounds);
        let sched = param_fact(&eff.sched_why(), &cap_uids);
        let holds_loans = param_holds(&eff, &cap_uids);
        // An S edge on a capability parameter is the call's own (`call_eff`), with the
        // supplied capability: only the rest migrates the caller's frames as a callee's.
        let mut moves = eff;
        for u in &cap_uids {
            moves.settle(*u);
        }
        self.scope.rparam_ids.clear();
        self.scope.root = None;
        // The parameters that are, hold or borrow an instance whose backing the body enters,
        // through any number of borrows (`Carry::held`, hole 7280), or name a type parameter an
        // instantiation may make one (decision 2905), unless the body destroys values of it,
        // which `destroys` already says (decision 715).
        let enters_backings = (ctx.backed_params(&param_refs).into_iter())
            .filter(|&i| {
                f.params.get(i).is_some_and(|p| {
                    let c = self.idx.carry(&p.ty);
                    c.held
                        || (c.generic
                            && !super::tywalk::names_destroyed(&p.ty, &ctx.destroyed_tparams))
                })
            })
            .collect();
        InstSummary {
            callbacks: envs,
            migrates: param_fact(&moves.strict_why(), &cap_uids),
            aborts,
            pauses,
            holds_params: (ctx.held_params(&param_refs).into_iter())
                .map(|(i, why)| (i, param_fact(&why, &cap_uids)))
                .collect(),
            enters_backings,
            borrows_caps,
            holds_caps,
            kept,
            cleanup_on,
            gets,
            puts,
            sched,
            holds_loans,
            holds_tokens: (self.token_holds.take().into_iter().flatten())
                .filter_map(|(u, why)| Some((index(&u)?, param_fact(&why, &cap_uids))))
                .collect(),
            holds_frames: (self.frame_holds.take().into_iter().flatten()).fold(
                BTreeMap::new(),
                |mut out: BTreeMap<usize, Fact>, ((u, _), why)| {
                    if let Some(i) = index(&u) {
                        (out.entry(i).or_default()).extend(param_fact(&why, &cap_uids));
                    }
                    out
                },
            ),
            holds_aborts: (self.abort_holds.take().into_iter().flatten())
                .filter_map(|(u, why)| Some((index(&u)?, param_fact(&why, &cap_uids))))
                .collect(),
            beside_tasks: export_beside(
                std::mem::take(&mut self.beside_tasks),
                index,
                exported,
                f.params,
            ),
            loans,
            bounds: bounds.to_vec(),
            why: Vec::new(),
            handler: None,
            // A shape change is a write: a footprint that records none says everything.
            writes: (ctx.param_foots.iter())
                .filter(|p| p.moves || p.foot != *Footprint::NONE)
                .map(|p| match p.foot == *Footprint::NONE {
                    true => (p.index, Footprint::All),
                    false => (p.index, p.foot.clone()),
                })
                .collect(),
            moves: (ctx.param_foots.iter())
                .filter(|p| p.moves)
                .map(|p| p.index)
                .collect(),
            gains,
            unstored,
            returned,
            within: BTreeSet::new(),
            destroys: std::mem::take(&mut ctx.destroyed_tparams),
            // A region the body binds itself stays as its binder: no caller's region is it.
            stores: (std::mem::take(&mut ctx.stored_tparams).into_iter())
                .map(|(t, rs)| {
                    let rs = rs.into_iter();
                    (
                        t,
                        rs.map(|r| sig_regions.get(&r).cloned().unwrap_or(r))
                            .collect(),
                    )
                })
                .collect(),
            // A function's undeclared parameter has the empty pool, whatever its destroyers'.
            destroy_pools: BTreeMap::new(),
        }
    }

    /// `f`'s body instance: `main` under the root's capabilities, any other function under
    /// bounds inferred from its body, starting from the declared ones (R-Bound).
    fn check_fn_unit(&mut self, f: Callee<'p>) -> InstSummary {
        // A parameter it may hand a `keep` op is written behind `&` (`kept_tparams`).
        let kept = crate::check::facts::kept_tparams(&self.idx, f.caps, f.tparams);
        self.scope = UnitScope {
            tparams: crate::check::facts::mark_kept(f.tparams, &kept).into(),
            caps: f.caps,
            ..UnitScope::default()
        };
        if f.foreign.is_some_and(|x| x.body.is_none()) {
            return InstSummary {
                gains: BTreeMap::new(),
                unstored: BTreeSet::new(),
                ..optimistic(&self.idx, f.params, Vec::new())
            };
        }
        if f.root {
            let bounds = self.root_bounds(f);
            // An export of a capability the root lacks was refused for it (R-ExportRoot), and its
            // body is checked as any function's.
            if bounds.len() == f.caps.len() {
                return self.check_fn_body(f, &bounds);
            }
        }
        if f.caps.is_empty() {
            let s = self.check_fn_body(f, &[]);
            self.check_override_interface(f, &s);
            return s;
        }
        let from = |c: &mut Self, start: &[CapBound]| {
            c.infer(
                UnitBounds::new(start.to_vec()),
                f.caps,
                false,
                |c: &mut Self, b| {
                    c.token_holds = Some(BTreeMap::new());
                    c.frame_holds = Some(BTreeMap::new());
                    c.abort_holds = Some(BTreeMap::new());
                    c.check_fn_body(f, &b.caps)
                },
            )
        };
        let mark = self.pass_mark();
        let start = self.declared_bounds(f);
        let (mut b, mut s) = from(self, &start);
        if f.public {
            // An undeclared `Panic` may unwind only where that costs the body nothing: one that
            // then fails, or needs a component its author would have to declare, is checked as
            // needing the halt, which removes both where the unwinding panic was their cause.
            let halting = self.bounds_halting(f, |_| true);
            let costs = (b.caps.iter().zip(start.iter().zip(&halting)))
                .any(|(b, (start, halting))| b != start && b != halting);
            if halting != start && (costs || !self.diags.is_empty()) {
                self.forget_pass(mark);
                let halt = halts();
                let why = b.why.into_iter();
                let why = why.filter(|c| matches!(&c.need, Need::Cap(_, n) if *n == halt));
                let why: Vec<Constraint> = why.collect();
                (b, s) = from(self, &halting);
                b.why.splice(0..0, why);
            }
            self.pub_bounds(f, &start, &b);
        }
        self.check_override_interface(f, &s);
        InstSummary { why: b.why, ..s }
    }

    /// R-Bound at each capability parameter of `pub` `f` whose inferred bound `b` is narrower
    /// than it declares: the parameter to declare, whole, and each component's provenance. When
    /// every constraint is an unguarded linear value's R-Edge, guarding it comes first. A
    /// `Panic` that must halt is no such component where the signature says nothing of it
    /// (`CapParam::infers_halt`): the interface publishes it.
    fn pub_bounds(&mut self, f: Callee, start: &[CapBound], b: &UnitBounds) {
        for (i, (p, (got, declared))) in f.caps.iter().zip(b.caps.iter().zip(start)).enumerate() {
            let published = halts();
            let inferred = p.infers_halt() && got.satisfies(&published);
            if got == declared || (inferred && *got == declared.narrow(&published)) {
                continue;
            }
            let why: Vec<(&Narrowing, &Constraint)> = (b.why.iter())
                .filter_map(|c| match &c.need {
                    Need::Cap(_, n) if inferred && *n == published => None,
                    Need::Cap(j, n) if *j == i => Some((n, c)),
                    Need::Cap(..) | Need::Iface(_) => None,
                })
                .collect();
            let mut needs: Vec<&Narrowing> = Vec::new();
            let mut notes = Vec::new();
            for (n, c) in &why {
                let also = if needs.contains(n) {
                    " also"
                } else {
                    needs.push(n);
                    ""
                };
                notes.push(Note {
                    span: c.span,
                    msg: format!("{}{also} required: {}", n.on(&p.name), c.provenance()),
                    surface: None,
                });
            }
            let mut whole = p.clone();
            for n in &needs {
                declare(&mut whole.bound, n);
            }
            let mut lead = String::new();
            let mut after = "`".to_string();
            let guards: Option<BTreeSet<&str>> = (why.iter())
                .map(|(_, c)| c.unguarded.as_ref().map(|u| u.name.as_str()))
                .collect();
            if let Some(guards) = guards.filter(|g| !g.is_empty()) {
                let had = |op: &str| declared.assumed().kinds.get(op).copied();
                let lost: Vec<String> = (needs.iter())
                    .filter_map(|n| match n {
                        Narrowing::Kind(op, _) => had(op).map(|k| format!("a `{k}` `{op}`")),
                        _ => None,
                    })
                    .collect();
                if !lost.is_empty() {
                    after = format!(
                        "`, which excludes callers that supply {}",
                        lost.join(" or ")
                    );
                }
                let guards: Vec<String> = guards.iter().map(|g| format!("`{g}`")).collect();
                lead = format!("guard {} (`… on_abort {{ … }}`), or ", guards.join(", "));
            }
            let comps: Vec<String> = needs.iter().map(|n| n.on(&p.name)).collect();
            let declare = Declare {
                before: format!(
                    "`{}` is `pub`, and its body needs {}: {lead}declare `",
                    f.name,
                    comps.join(", ")
                ),
                param: whole,
                after,
                applicable: false,
            };
            let d = self.err_blamed(Rule::Bound, p.span, declare.core(), notes, Blame::new());
            // A failure under a handler that `pub` `f`'s atom admits only by its effect's
            // default (`Clock`'s `migrates`, `Fork`'s `cross`): narrowing that atom removes
            // it too, where declaring `p`'s component may only move the refusal to the caller.
            let admits = (why.iter()).find_map(|(_, c)| c.admits.clone());
            if let Some(d) = d.and_then(|i| self.diags.get_mut(i)) {
                if d.declare.is_none() {
                    d.declare = Some(Box::new(declare));
                }
                if d.admits.is_none() {
                    d.admits = admits;
                }
            }
            self.chain(d, why.iter().map(|&(_, c)| c));
        }
    }

    /// The compile-time root's signatures for a `const` initialiser's capabilities as exact
    /// bounds (R-Comptime clause 1): `Alloc`/`Free` serve `ct`. A root effect the compile-time
    /// root lacks (R-Bound at the `const`) is checked under the root's signature.
    fn comptime_bounds(&self, c: &ConstDecl) -> Vec<CapBound> {
        (c.caps.iter())
            .filter_map(|cp| {
                let r = prelude::comptime_root(&cp.effect)
                    .or_else(|| prelude::root(&cp.effect, &[]))?;
                Some(self.root_bound(&cp.effect, Vec::new(), r, prelude::CT))
            })
            .collect()
    }

    /// The root's signatures for `main`'s capabilities as exact bounds (`check_main` has
    /// reported a missing root handler); `Alloc`/`Free` serve the ambient region.
    fn root_bounds(&mut self, main: Callee) -> Vec<CapBound> {
        (main.caps.iter())
            .filter_map(|cp| self.root_cap_bound(cp))
            .collect()
    }

    /// The root's signature for root function capability `cp`, if the root supplies one.
    fn root_cap_bound(&mut self, cp: &CapParam) -> Option<CapBound> {
        let args = self.cap_param_args(cp, &[]);
        match prelude::root(&cp.effect, &args) {
            Some(r) => Some(self.root_bound(&cp.effect, args, r, prelude::HEAP)),
            None => self.foreign_bound(&cp.effect),
        }
    }

    /// The root's signature for a capability of foreign effect `effect` (W-Root clause 6): the
    /// effect's kinds, its linked handler's attributes, and as row what either of its handlers
    /// runs, Δ_inst's root capabilities and the ambient atoms its clauses reach (a linked extern's
    /// declared row), so `main` is checked once whichever handler a build installs.
    fn foreign_bound(&mut self, effect: &str) -> Option<CapBound> {
        let link = self.idx.foreign_handler(effect, Foreign::Link)?;
        let model = self.idx.foreign_handler(effect, Foreign::Model);
        let mut row = BTreeSet::new();
        for h in std::iter::once(link).chain(model) {
            for cp in &h.caps {
                if let Some(r) = prelude::root(&cp.effect, &[]) {
                    row.insert(Atom::named(cp.effect.as_str()));
                    row.extend(ground_atoms(r.ground()));
                }
            }
            let reach = self.unit_reach(Unit::Handler(&h.name));
            row.extend(reach.ambient.iter().map(|a| Atom::row(a)));
        }
        let base = self.effect_sig(effect, Vec::new());
        Some(CapBound::exact(CapSig {
            row,
            attrs: link.attrs.clone(),
            // The `_` of its op signatures is the root's, which is `heap` (R-Home clause 2).
            region: (self.idx.carries_region(effect)).then(|| prelude::HEAP.to_string()),
            ..base
        }))
    }

    /// R-Residual: the declared capabilities of `f`, the residual `residual` of its body (whose
    /// sites `eff` holds) and the body's edges must be admitted by its bound `written`
    /// (`bound::Bound::admits`): each effect atom by its names, each ground atom by its ground
    /// atoms, the edges by its edges. An atom of an effect a reported declaration includes is not
    /// reported again as residual.
    pub(in crate::check) fn check_residual(
        &mut self,
        f: Callee,
        written: &BoundExpr,
        residual: &BTreeSet<Atom>,
        eff: &Eff,
    ) {
        let Some(bound) = self.idx.fn_bound(f.name).cloned() else {
            return;
        };
        let alias = written.to_string();
        let note = || Note {
            span: f.bound_span,
            msg: format!("`{}` runs within `{alias}` here", f.name),
            surface: None,
        };
        let mut reported: Vec<&str> = Vec::new();
        for p in f.caps {
            // A capability handed in is every op of its effect; the clause row of each one
            // supplied is held at the call (R-BoundSupply).
            if !bound.admits(Charge::Effect(&p.effect), &self.idx) {
                let msg = format!(
                    "`{}` declares `{}: {}`, which `{alias}` excludes",
                    f.name, p.name, p.effect
                );
                self.err_noted(Rule::Residual, p.span, msg, vec![note()]);
                reported.push(&p.effect);
            }
        }
        // The root supplies a root function's capabilities, so it is their caller: each one's
        // clause row, the root handler's ground row, is held to the bound there (R-BoundSupply
        // clause 1). One whose effect the bound excludes was reported above.
        if f.root {
            let sigs: Vec<(&CapParam, CapBound)> = (f.caps.iter())
                .filter_map(|p| Some((p, self.root_cap_bound(p)?)))
                .collect();
            for (p, sig) in &sigs {
                let row = &sig.assumed().row;
                let handed = Handed {
                    sig: sig.assumed(),
                    run: Run::Charged,
                    charge: sig.assumed().atom(),
                    why: None,
                    say: Box::new(|bad, _| {
                        format!(
                            "the root supplies `{}`'s `{}` capability `{}` with clause row {{{}}}; {{{}}} is not within `{alias}`",
                            f.name,
                            p.effect,
                            p.name,
                            atom_list(row),
                            atom_list(bad)
                        )
                    }),
                };
                let notes = || vec![note()];
                let ext = Extent::bounded(&bound, p.span, &notes);
                self.enter_extent(&ext, vec![Held::Cap(handed)]);
            }
        }
        let shown = |n: &EffAtom| reported.iter().any(|r| self.idx.includes(r, n.effect()));
        let outside: Vec<&Atom> = (residual.iter())
            .filter(|a| !bound_admits(&bound, a, &self.idx))
            .filter(|a| !matches!(a, Atom::Named(n) if shown(n)))
            .collect();
        for a in outside {
            let msg = format!(
                "the residual row of `{}` contains `{a}`, which `{alias}` excludes",
                f.name
            );
            let at = eff.site_of(a).unwrap_or(f.span);
            let rule = self.ground_rule(a, at);
            self.err_noted(rule, at, msg, vec![note()]);
        }
        for x in eff.beyond(bound.edges) {
            let msg = x.against(&format!("`{}`", f.name));
            let at = x.at.unwrap_or(f.span);
            let notes = self.way(&x, Some(at)).into_iter().chain([note()]).collect();
            self.err_blamed(Rule::Residual, at, msg, notes, vec![x.why]);
        }
    }

    /// `h`'s body instance: its clauses and `finally` checked once, under bounds on Δ_inst,
    /// the answer type and the resume envelope inferred from them alone (R-Bound).
    pub(in crate::check) fn check_handler_unit(&mut self, h: &'p HandlerDecl) -> InstSummary {
        let kept = crate::check::facts::kept_tparams(&self.idx, &h.caps, &h.tparams);
        self.scope = UnitScope {
            tparams: crate::check::facts::mark_kept(&h.tparams, &kept).into(),
            caps: &h.caps,
            ..UnitScope::default()
        };
        let start = UnitBounds::new(self.start_bounds(&h.caps, None, false));
        let stat = self.handler_static(h);
        // A trait bound's clauses perform every op of its row on arguments of no value: the
        // facts are what is wanted, and nothing in them is reported (R-Canon clause 4).
        let bound = self.idx.is_canon_bound(&h.name);
        self.mute += u32::from(bound);
        // The body instance sees its fields' referents as its caller's (`*self` reaches nothing):
        // each `with` checks what they borrow against the facts (`WithFacts::marks`).
        let (b, s) = self.infer(start, &h.caps, true, |c, b| {
            c.frame_holds = Some(BTreeMap::new());
            c.abort_holds = Some(BTreeMap::new());
            c.check_handler_body(h, &stat, b)
        });
        self.mute -= u32::from(bound);
        // A write the declaration does not admit is the handler's error, whatever the bounds.
        self.undeclared_writes(h);
        if h.foreign.is_some() {
            self.root_supplies(h, &b.caps);
        }
        let handler = s.handler.map(|hi| HandlerIface {
            answer: match hi.answer {
                Answer::Open(_) => Answer::Open(b.answer),
                fixed => fixed,
            },
            resume: b.resume,
            facts: hi.facts,
        });
        let mut summary = InstSummary {
            why: b.why,
            handler,
            ..s
        };
        if bound {
            if let Some(hi) = &mut summary.handler {
                let held = self.canon_bound_loans(h);
                let facts = std::sync::Arc::make_mut(&mut hi.facts);
                facts.esc.loans.caps.extend(held);
            }
        } else {
            self.canon_glue(h, &summary);
            self.check_canon_conformance(h, &summary);
        }
        summary
    }

    /// Checks `s`'s drop glue under `bounds`; returns what a destroy that runs it sees, over
    /// its capability parameters: whether it may move the task to another thread (R-Migrate)
    /// or reach a scheduling point (R-Loan), and its loans.
    pub(in crate::check) fn check_drop_body(
        &mut self,
        s: &'p StructDecl,
        drop: &'p DropDecl,
        bounds: &[CapBound],
    ) -> InstSummary {
        let caps = assumed_caps(&drop.caps, bounds);
        let (mut ctx, mut flow) = self.new_ctx(caps);
        let (cap_uids, cap_nodes) = self.bind_cap_params(&mut ctx, &mut flow);
        ctx.outer_nodes = cap_nodes.iter().flat_map(|&(n, s)| [n, s]).collect();
        ctx.self_ty = Some(self.glue_self_ty(s));
        ctx.ret_ty = Some(Ty::Unit);
        ctx.body_scope = ctx.scopes.len();
        // `*self` is received first (`receive_self`): borrows of `self`'s fields point into it
        // (R-ShapeStable), what they borrow outlives the glue (R-Escape), and the fields it
        // owns hold what they borrow.
        self.declare_self_state(&mut ctx, &mut flow);
        self.declare_self_deps(&mut ctx, &mut flow);
        self.receive_self(&mut ctx, &mut flow, &s.fields);
        let home = self
            .idx
            .home_owner_fields(s)
            .first()
            .map(|f| (f.name.as_str(), HOME));
        self.own_self_fields(&mut ctx, &mut flow, &s.fields, true, home);
        let ExprInfo { ty, mut eff, .. } = self.check_block(&mut ctx, &mut flow, &drop.body);
        self.expect_ty(&Ty::Unit, &ty, drop.body.span);
        if let Some((rf, _)) = flow.exits.remove(&(OUTER, false)) {
            self.absorb(&mut ctx, &mut flow, rf, drop.body.span);
        }
        // What it stores behind `self`'s fields outlives it; glue never aborts (R-DropRow).
        let who = format!("the drop glue of `{}`", s.name);
        let told = self.leave_self(&ctx, &[(&flow, fixed())], &who, &s.fields);
        let stores = std::mem::take(&mut self.glue_stores);
        // One that no origin follows is told by the types: whoever drops the value sees no call.
        let fields: Vec<&Ty> = s.fields.iter().map(|f| &f.ty).collect();
        let unseen = ctx.unsafe_store.or(ctx.unsafe_code).filter(|_| {
            stores.is_empty() && self.unseen_landing(&fields, &fields, |_| true).is_some()
        });
        for at in stores.into_iter().chain(unseen) {
            if !told {
                self.err(Rule::Store, at, crate::check::expr::UNCONFINED);
            }
        }
        if !eff.aborts.is_empty() {
            self.err_blamed(
                Rule::DropRow,
                eff.edge_site(ONLY_A).unwrap_or(drop.body.span),
                format!("drop glue of `{}` may abort", s.name),
                Vec::new(),
                vec![eff.aborts_why(|_| true)],
            );
        }
        for (f, t) in self.unconsumed_fields(&ctx, &flow) {
            self.err(
                Rule::Linear,
                drop.body.span,
                format!("linear field `{f}: {t}` of `{}` is not consumed by its destructor on every path", s.name),
            );
        }
        if !flow.dead {
            self.destroy_left_fields(&ctx, &flow, s, Some(drop.body.span));
        }
        // An S edge on a capability parameter is the destroy's own (`call_eff` over the glue's
        // capabilities), with the supplied capability: only the rest migrates as a callee's.
        let mut moves = eff.clone();
        for u in &cap_uids {
            moves.settle(*u);
        }
        // Loans between the glue's own capability parameters: the destroy site checks them
        // against what it supplies, as a call does (R-Loan). Its `get⟨r⟩` atoms reach destroy
        // sites through `drop_body_gets`, not this summary.
        let states = cap_uids.iter().zip(&cap_nodes).map(|(&u, n)| (u, n.1));
        eff.loans.caps.union(ctx.lent_loans(states));
        let mut loans = eff::export_loans(&eff.loans, &cap_uids, |_| false);
        // Loans held where the backing of an owner `self` holds runs, which only the
        // destruction, supplying `self`, sees (R-Loan clause 12, `Ctx::judges`).
        for &(u, x) in &ctx.marks_of(ctx.self_deps).backed_loans {
            if let Some(a) = cap_uids.iter().position(|c| *c == u) {
                let site = LoanSite::Backing(crate::syntax::SELF_PARAM.to_string());
                loans.calls.insert((a, site, x.at_backing()));
            }
        }
        let kept = export_kept(&eff.kept, |u| cap_uids.iter().position(|c| c == u));
        InstSummary {
            migrates: param_fact(&moves.strict_why(), &cap_uids),
            // What `self`'s fields borrow, as what a parameter does (R-Migrate clause 6).
            holds_params: (ctx.marks_of(ctx.self_deps).held.into_iter())
                .map(|why| (0, param_fact(&why, &cap_uids)))
                .collect(),
            pauses: pause_ops(&eff, &cap_uids, bounds),
            sched: param_fact(&eff.sched_why(), &cap_uids),
            holds_loans: param_holds(&eff, &cap_uids),
            // The destruction reads the storage named here as all its value's glue writes.
            beside_tasks: export_beside(
                std::mem::take(&mut self.beside_tasks),
                |u| cap_uids.iter().position(|c| c == u),
                |s| match s {
                    Storage::Region(r) if r != HOME => None,
                    s => Some(s.clone()),
                },
                &[],
            ),
            loans,
            kept,
            // The type parameters the glue destroys, which each instance checks against the
            // capabilities it supplies (R-DropRow clause 16).
            destroys: std::mem::take(&mut ctx.destroyed_tparams),
            ..optimistic(&self.idx, &[], Vec::new())
        }
    }
}
