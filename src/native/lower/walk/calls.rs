//! Calls and performs: of a callback, a `dyn` box or a named function, the op of a capability,
//! and the root's `Lock`.

use super::*;

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    /// A call of callback `vb` (`callee`) whose unwind local the caller checks; `frame`: a
    /// `dyn` call R-FrameAlloc clause 12 names (`call_dyn`).
    pub(super) fn call_var(
        &mut self,
        (callee, frame): (&str, bool),
        vb: VarBinding,
        caps: &'p [CapArg],
        args: &'p [Expr],
        span: Span,
    ) -> Res<(Option<Operand>, Ty, Option<LocalId>)> {
        if super::super::dynbox::is_dyn(&vb.ty) {
            return self.call_dyn((callee, frame), &vb, caps, args, span);
        }
        let mut cap_ops = Vec::with_capacity(caps.len());
        let mut cap_ids = Vec::with_capacity(caps.len());
        for c in caps {
            let (cid, cptr) = self.site_cap(c, span)?;
            cap_ids.push(cid);
            cap_ops.push(cptr);
        }
        let Ty::Fn(fty) = &vb.ty else {
            return Err(format!("`{callee}` is not callable").into());
        };
        let FnTy {
            caps: cb_caps,
            params: pts,
            ret,
            ..
        } = &**fty;
        let mut arg_ops = Vec::with_capacity(args.len());
        let mut arg_tys = Vec::with_capacity(args.len());
        self.hold_operands();
        for (i, a) in args.iter().enumerate() {
            let exp_pt = pts.get(i);
            let Lowered {
                op: Some(op),
                ty: aty,
                closure: clos,
                ..
            } = self.lower_expr_full(a, exp_pt)?
            else {
                self.take_operands();
                return Ok((None, ret.clone(), None));
            };
            self.hold_operand(&op, &aty);
            self.hand_off(clos);
            arg_ops.push(op);
            arg_tys.push(aty);
        }
        self.take_operands();
        let mut reg_map: BTreeMap<String, String> = BTreeMap::new();
        for (slot, r) in cap_param_regions(cb_caps, &cap_ids) {
            reg_map.entry(slot).or_insert(r);
        }
        for (pt, aty) in pts.iter().zip(&arg_tys) {
            collect_region_pairs(pt, aty, &mut reg_map);
        }
        let rty = ret.map_regions(&|r| reg_map.get(r).cloned().unwrap_or_else(|| r.to_string()));
        let rmty = self.cx.mir_ty(&rty, span)?;
        if let Some(clos) = &vb.closure {
            let clos_place = self.var_place(&vb)?;
            let env_addr = self.closure_env(clos, Operand::Place(clos_place))?;
            let mut full_args = vec![env_addr];
            full_args.extend(cap_ops);
            full_args.extend(arg_ops);
            let func = self.closure_call_fn(clos, caps, &cap_ids)?;
            let callee = Callee::Fn(func);
            let (dst, unw) = self.call_fallible(rmty, callee, full_args);
            return Ok((Some(Operand::local(dst, rmty)), rty, Some(unw)));
        }
        let clos_place = self.var_place(&vb)?;
        // Each capability as the `Ptr` every closure function declares for it (a root `Panic`
        // the user's code passes is its site, a `Str`): the call's signature is then the one
        // the checks of an escaped closure's function compare it with (`frame::lay_out_frames`
        // for a stub, `lower`'s for a function under the root's handlers).
        let mut full_args: Vec<Operand> = (cap_ops.into_iter())
            .map(|op| match op.ty() {
                MirTy::Ptr => op,
                _ => self.temp(MirTy::Ptr, Rvalue::Use(op)),
            })
            .collect();
        full_args.extend(arg_ops);
        if !cap_ids.is_empty() {
            let sig = (full_args.iter().map(Operand::ty).collect(), rmty);
            let names = closures::effect_names(self.cx.idx, cb_caps, &self.ty_subst);
            self.cx.indirect_caps.insert((sig, names, cap_ids));
        }
        let callee = Callee::Closure(Operand::Place(clos_place));
        let (dst, unw) = self.call_fallible(rmty, callee, full_args);
        Ok((Some(Operand::local(dst, rmty)), rty, Some(unw)))
    }

    pub(super) fn lower_call_named(
        &mut self,
        (callee, frame): (&str, bool),
        targs: &'p [(Ty, Span)],
        caps: &'p [CapArg],
        args: &'p [Expr],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        if let Some((en, v)) = self.cx.idx.variant(callee) {
            return self.lower_variant_lit(en, v, targs, args, expected);
        }

        if let Some(ext) = self.cx.idx.extern_decl(callee) {
            let mut arg_ops = Vec::with_capacity(args.len());
            for (a, p) in args.iter().zip(&ext.params) {
                let Lowered {
                    op: Some(op),
                    closure,
                    ..
                } = self.lower_expr_full(a, Some(&p.ty))?
                else {
                    return Ok(Lowered::of(None, ext.ret.clone()));
                };
                let op = match closure {
                    Some(c) => self.foreign_callback(c, op, &p.ty, span)?,
                    None => op,
                };
                arg_ops.push(op);
            }
            let sym = self.cx.instantiate_extern(ext)?;
            if ext.as_static().is_some() {
                return Ok(Lowered::of(Some(Operand::Symbol(sym)), ext.ret.clone()));
            }
            let ret_mty = self.cx.mir_ty(&ext.ret, span)?;
            let dst = self.new_local(ret_mty);
            if ext.abi == crate::syntax::Abi::CUnwind {
                let unw = self.new_local(MirTy::Ptr);
                self.push_stmt(MirStmt::Call {
                    dst: Place::local(dst, ret_mty),
                    callee: Callee::Fn(sym),
                    ret: RetShape::Fallible { unw },
                    args: arg_ops,
                });
                self.check_unw(unw)?;
            } else {
                self.push_stmt(MirStmt::Call {
                    dst: Place::local(dst, ret_mty),
                    callee: Callee::Fn(sym),
                    ret: RetShape::Plain,
                    args: arg_ops,
                });
            }
            if ext.ret == Ty::Never {
                self.emit_unreachable();
                return Ok(Lowered::of(None, Ty::Never));
            }
            return Ok(Lowered::of(
                Some(Operand::local(dst, ret_mty)),
                ext.ret.clone(),
            ));
        }
        let fdecl = self
            .cx
            .idx
            .fn_decl(callee)
            .ok_or_else(|| Outside::at(format!("unknown function `{callee}`"), span))?;
        let inst_targs: Vec<Ty> = targs.iter().map(|(t, _)| self.subst_ty(t)).collect();
        let mut given = Given::default();
        for (i, c) in caps.iter().enumerate() {
            let cap = self.site_cap(c, span)?;
            if self.cap_arg_shielded(c) {
                given.shielded.push(i);
            }
            given.caps.push(cap);
        }
        let canon =
            |i: usize, h: &str| matches!(&given.caps[i].0, CapId::User(u) if u.handler == h);
        let (fdecl, inst_targs) =
            (self.cx.idx.overridden_by(fdecl, &inst_targs, canon)).unwrap_or((fdecl, inst_targs));
        let fn_tsub = subst_for(&fdecl.tparams, &inst_targs);
        self.hold_operands();
        for (i, (a, p)) in args.iter().zip(&fdecl.params).enumerate() {
            let exp_pt = p.ty.subst_ty(&fn_tsub);
            let Lowered {
                op: Some(op),
                ty: aty,
                region_id: arid,
                closure: clos,
            } = self.lower_expr_full(a, Some(&exp_pt))?
            else {
                self.take_operands();
                return Ok(Lowered::of(None, fdecl.ret.subst_ty(&fn_tsub)));
            };
            self.hold_operand(&op, &aty);
            // A literal that may suspend is stepped, and one built per direct call is built,
            // in an instance of the callee specialised to it; the latter not where the callee's
            // instances would nest one per literal without end (`specialises`).
            match clos {
                Some(c)
                    if c.suspends
                        || (c.template).is_some_and(|t| self.cx.specialises(&fdecl.name, t)) =>
                {
                    (given.closures).push((i, c.func.clone(), c.shielded()))
                }
                c => self.hand_off(c),
            }
            given.args.push((op, aty, arid));
        }
        self.take_operands();
        for (a, (_, ty, region)) in args.iter().zip(&mut given.args) {
            if region.is_none() {
                *region = match owner_var(a) {
                    Some(v) => self.lookup_var(v).and_then(|vb| vb.region_id.clone()),
                    None => self.self_owner_region(a, ty),
                };
            }
        }
        self.call_fn(fdecl, &inst_targs, given, frame, span)
    }

    /// The call of `fdecl` at type arguments `inst_targs` on what it is `given`, evaluated;
    /// `frame`: R-FrameAlloc clause 5 names it.
    pub(in crate::native::lower) fn call_fn(
        &mut self,
        fdecl: &'p FnDecl,
        inst_targs: &[Ty],
        given: Given,
        frame: bool,
        span: Span,
    ) -> ExprRes {
        let Given {
            caps,
            shielded,
            args,
            closures,
        } = given;
        let fn_tsub = subst_for(&fdecl.tparams, inst_targs);
        let (cap_ids, mut call_args): (Vec<CapId>, Vec<Operand>) = caps.into_iter().unzip();
        let mut reg_map: BTreeMap<String, String> = BTreeMap::new();
        for (p, (_, _, region)) in fdecl.params.iter().zip(&args) {
            if let Some(r) = region {
                reg_map.insert(p.name.clone(), r.clone());
            }
        }
        for (slot, r) in cap_param_regions(&fdecl.caps, &cap_ids) {
            reg_map.entry(slot).or_insert(r);
        }
        // An owner parameter's written brand (`o: Pool[r; N]`, `o: &mut Pool[_; N]`) is the
        // region of the owner passed (R-Home clause 6), which the callee's handles typed by it
        // and its result name.
        for p in &fdecl.params {
            if let Ty::Owner(_, Some(b), _) = under_borrows(&p.ty)
                && b != crate::prelude::HEAP
                && let Some(r) = reg_map.get(&p.name).cloned()
            {
                reg_map.entry(b.clone()).or_insert(r);
            }
        }
        for (p, (_, aty, _)) in fdecl.params.iter().zip(&args) {
            collect_region_pairs(&p.ty, aty, &mut reg_map);
        }
        call_args.extend(args.into_iter().map(|(op, ..)| op));
        // A callee's `_` that nothing above fixed is its caller's.
        if let Some(r) = self.reg_subst.get(AMBIENT) {
            reg_map.entry(AMBIENT.into()).or_insert_with(|| r.clone());
        }
        let reg_args: Vec<(String, String)> = reg_map
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        let mut pool_regs = Vec::new();
        for (_, r) in &reg_args {
            if self.pool_places.contains_key(r) && !pool_regs.contains(r) {
                pool_regs.push(r.clone());
            }
        }
        // A pool passed by value in a region this code keeps a pool of is stored into that
        // pool's cell, where the callee binds its parameter (`instantiate_fn`).
        for (i, p) in fdecl.params.iter().enumerate() {
            if matches!(p.ty.subst_ty(&fn_tsub), Ty::Owner(RegionClass::Pool, ..))
                && let Some(cell) = (reg_map.get(&p.name)).and_then(|r| self.pool_places.get(r))
                && !matches!(&call_args[cap_ids.len() + i], Operand::Place(a) if a == cell)
            {
                let cell = cell.clone();
                let op = call_args[cap_ids.len() + i].clone();
                self.assign(cell, Rvalue::Use(op));
            }
        }
        for (i, preg) in pool_regs.iter().enumerate() {
            let pp = self.pool_places[preg].clone();
            let p_addr = self.addr_of_place(pp);
            call_args.insert(cap_ids.len() + i, p_addr);
        }
        let ret_ty = fdecl
            .ret
            .map_regions(&|r| reg_map.get(r).cloned().unwrap_or_else(|| r.to_string()))
            .subst_ty(&fn_tsub);
        let ret_mty = self.cx.mir_ty(&ret_ty, span)?;

        let arena_regs = self.arena_regs(inst_targs);
        let spec = CallSpec {
            reg_args,
            pool_regs,
            arena_regs,
            shielded,
            closures,
        };
        let sym = (self.cx).instantiate_fn(fdecl, inst_targs, &cap_ids, spec)?;
        // R-FrameAlloc clause 5: the callee's frame is a chunk of the `Alloc` this call supplies
        // for its first, taken here and given back once the call is done, whether or not the
        // frame pass finds a recursive step call to put in it (the interpreter takes it alike).
        // The root's is the heap's frame of the callee's own size, which no clause observes.
        let chunk =
            match (fdecl.caps.iter()).position(|c| self.cx.idx.role(&c.effect) == Role::Alloc) {
                Some(j) if frame && cap_ids[j] != CapId::Root(RootEffect::Alloc) => {
                    let (backing, env) = self.backing_pair(&cap_ids[j], &call_args[j], span)?;
                    let dst = self.new_local(MirTy::Ptr);
                    self.push_stmt(MirStmt::FrameChunk {
                        dst,
                        backing: backing.clone(),
                        env: env.clone(),
                    });
                    Some((backing, env, Operand::local(dst, MirTy::Ptr)))
                }
                _ => None,
            };
        let callee = Callee::Fn(sym);
        let (dst, unw) = self.call_fallible(ret_mty, callee, call_args);
        if let Some((backing, env, fp)) = chunk {
            let layout = crate::native::passes::frame::chunk_layout();
            let args = [backing, env, fp].into_iter().chain(layout);
            self.rt(None, RtFn::FrameChunkFree, args.collect());
        }
        self.check_unw(unw)?;
        if ret_ty == Ty::Never {
            self.emit_unreachable();
            return Ok(Lowered::of(None, Ty::Never));
        }
        // An owner the callee gives back in a region of the caller's owners is that owner,
        // moved through the call (R-Owner clause 1).
        let region_id = match &fdecl.ret {
            Ty::Owner(_, Some(b), _) => reg_map.get(b).filter(|r| self.owner_bound(&ret_ty, r)),
            _ => None,
        };
        Ok(Lowered {
            region_id: region_id.cloned(),
            ..Lowered::of(Some(Operand::local(dst, ret_mty)), ret_ty)
        })
    }

    /// `Isa.level()` of capability `c` (systems.md §18.4 "A kernel chosen by level"): the level
    /// of the features `c` proves with the build's target's, which the emitter answers as a
    /// constant, so of the chain of tests below one variant is written and the rest fold away.
    fn lower_isa_level(&mut self, c: &CapId) -> Res<(Option<Operand>, Ty)> {
        use crate::prelude::IsaLevel;
        let features = self.cx.cap_features(c);
        let name = "IsaLevel";
        let (e, _) = self
            .cx
            .prelude_variant(name, &[], IsaLevel::Baseline.variant())?;
        let dst = self.new_local(MirTy::Struct(e));
        let join = self.new_block();
        for level in IsaLevel::ALL.into_iter().rev() {
            let (_, v) = self.cx.prelude_variant(name, &[], level.variant())?;
            if level == IsaLevel::Baseline {
                self.write_variant(dst, e, &v, Vec::new());
                break;
            }
            let is = self.temp(MirTy::Bool, Rvalue::IsaLevelIs { features, level });
            let (yes, no) = (self.new_block(), self.new_block());
            self.branch(is, yes, no);
            self.cur = Some(yes);
            self.write_variant(dst, e, &v, Vec::new());
            self.terminate(Terminator::Goto(join));
            self.cur = Some(no);
        }
        self.terminate(Terminator::Goto(join));
        self.cur = Some(join);
        let ty = Ty::Named(name.into(), None, Vec::new());
        Ok((Some(Operand::local(dst, MirTy::Struct(e))), ty))
    }

    pub(super) fn lower_perform(
        &mut self,
        cap_name: &str,
        op_name: &str,
        args: &'p [Expr],
        span: Span,
    ) -> Res<(Option<Operand>, Ty)> {
        let cb = self
            .lookup_cap(cap_name)
            .ok_or_else(|| Outside::at(format!("unknown capability `{cap_name}`"), span))?
            .reached()
            .clone();
        if cb.id == CapId::Root(RootEffect::Lock) {
            if op_name != WITH_LOCK_OP || args.len() != 2 {
                return Err(Outside::at("`Lock` has one op, `with_lock(&m, f)`,", span));
            }
            return self.lower_with_lock(&args[0], &args[1], span);
        }
        if let CapId::User(inst) = &cb.id
            && (self.cx.idx.handler(&inst.handler))
                .is_some_and(|h| crate::prelude::answers_isa_level(h, op_name))
        {
            return self.lower_isa_level(&cb.id);
        }
        let (eff_base, eff_args) = match &cb.id {
            CapId::Root(eff) => (eff.name(), Vec::new()),
            CapId::Opaque(key) => return Err(outside(format_args!("root `{key}`"), span)),
            CapId::ArenaAlloc(_) | CapId::PoolAlloc(_) => (Role::Alloc.effect(), Vec::new()),
            CapId::ArenaFree(_) => (Role::Free.effect(), Vec::new()),
            CapId::User(inst) => (inst.effect.name(), inst.args.clone()),
        };
        let (op_decl, mut param_tys, mut op_ret) = (self.cx)
            .op_subst_for(eff_base, &eff_args, op_name)
            .ok_or_else(|| format!("unknown op `{eff_base}.{op_name}`"))?;
        // A user handler's op signatures name its instance's `_`, the region its capability
        // carries (R-Home clause 14), not the performer's.
        if let CapId::User(inst) = &cb.id
            && let Some(r) = &inst.region
        {
            let inst_region = |s: &str| {
                if s == AMBIENT {
                    r.clone()
                } else {
                    s.to_string()
                }
            };
            param_tys = param_tys
                .iter()
                .map(|t| t.map_regions(&inst_region))
                .collect();
            op_ret = op_ret.map_regions(&inst_region);
        }

        let mut arg_ops = Vec::with_capacity(args.len());
        let mut closures = Vec::new();
        // Only a `tail` or `fallible` clause is instantiated per literal (`invoke_user_clause`):
        // one that may suspend, or, since `task(f)` runs `f` from a task frame, any for a
        // task-making handler, or a `held` one in a program with groups, where a clause may
        // forward it to a task-making handler's (R-Held clause 1); one built per call from its
        // template too, where that nests no clause instances without end (`specialises`).
        let (specialises, tasker, unit) = match &cb.id {
            CapId::User(inst) => {
                let h = self.cx.idx.handler(&inst.handler);
                let cl = h.and_then(|h| self.cx.clause_of(h, op_name));
                (
                    cl.is_some_and(|c| {
                        matches!(self.cx.kinds.kind(c), Kind::Tail | Kind::Fallible)
                    }),
                    h.is_some_and(makes_tasks),
                    Some(format!("{}.{op_name}", inst.handler)),
                )
            }
            _ => (false, false, None),
        };
        self.hold_operands();
        for (i, (a, pt)) in args.iter().zip(&param_tys).enumerate() {
            let held = op_decl.params.get(i).is_some_and(|p| p.held);
            let literal = held.then(|| held_literal(a)).flatten();
            let outer = std::mem::replace(&mut self.held_capture, literal);
            let lowered = self.lower_expr_full(a, Some(pt));
            self.held_capture = outer;
            let Lowered {
                op: Some(op),
                ty: aty,
                closure: clos,
                ..
            } = lowered?
            else {
                self.take_operands();
                return Ok((None, op_ret));
            };
            self.hold_operand(&op, &aty);
            if held && let Some(c) = &clos {
                self.hold_captures(c);
            }
            let templated = |cx: &LowerCtx<'_, '_>, c: &ClosureInfo| {
                (c.template).is_some_and(|t| unit.as_deref().is_some_and(|u| cx.specialises(u, t)))
            };
            match clos {
                Some(c)
                    if specialises
                        && (c.suspends
                            || templated(self.cx, &c)
                            || tasker
                            || (held && self.cx.groups.word)) =>
                {
                    closures.push((i, c.func.clone(), c.shielded()))
                }
                c => self.hand_off(c),
            }
            arg_ops.push(op);
        }
        self.take_operands();
        match &cb.id {
            CapId::Root(eff) => match eff {
                RootEffect::Panic | RootEffect::Fatal => {
                    let msg = arg_ops
                        .into_iter()
                        .next()
                        .unwrap_or(Operand::Str(String::new()));
                    let at = self.trap_at(&cb.ptr, span);
                    self.terminate(Terminator::Fatal { msg, at });
                    Ok((None, Ty::Never))
                }
                RootEffect::Process => {
                    self.terminate(Terminator::Halt(Operand::Str("abort".into())));
                    Ok((None, Ty::Never))
                }
                RootEffect::Throw => {
                    let msg = arg_ops
                        .into_iter()
                        .next()
                        .unwrap_or(Operand::Str(String::new()));
                    let ptr_loc = self.temp_local(MirTy::Ptr, Rvalue::Use(cb.ptr.clone()));
                    let slot_place = Place::deref(ptr_loc, MirTy::Str);
                    self.assign(slot_place, Rvalue::Use(msg));
                    self.check_unw(ptr_loc)?;
                    self.emit_unreachable();
                    Ok((None, Ty::Never))
                }
                RootEffect::Signal => {
                    let msg = arg_ops
                        .into_iter()
                        .next()
                        .unwrap_or(Operand::Str(String::new()));
                    self.rt(None, RtFn::Signal, vec![msg]);
                    Ok((Some(Operand::Unit), Ty::Unit))
                }
                RootEffect::Stdout | RootEffect::Stderr if op_name == "try_write" => {
                    let [b] = <[Operand; 1]>::try_from(arg_ops)
                        .map_err(|_| Outside::at("`try_write` takes one operand", span))?;
                    let rm = self.cx.mir_ty(&op_ret, span)?;
                    let dst = self.new_local(rm);
                    let out = self.addr_of_place(Place::local(dst, rm));
                    let (ptr, len) = self.view_parts(b);
                    let err = Operand::Fixed(IntTy::I8, i128::from(*eff == RootEffect::Stderr));
                    self.rt(None, RtFn::StreamTry, vec![ptr, len, err, out]);
                    Ok((Some(Operand::local(dst, rm)), op_ret))
                }
                RootEffect::Stderr if op_name == "write_bytes" => {
                    let Some(arg) = arg_ops.into_iter().next() else {
                        return Err(outside("`Stderr.write_bytes` without its operand", span));
                    };
                    let (ptr, len) = self.view_parts(arg);
                    self.rt(None, RtFn::StderrBytes, vec![ptr, len]);
                    Ok((Some(Operand::Unit), Ty::Unit))
                }
                RootEffect::Stderr => {
                    let msg = arg_ops
                        .into_iter()
                        .next()
                        .unwrap_or(Operand::Str(String::new()));
                    self.rt(None, RtFn::Stderr, vec![msg]);
                    Ok((Some(Operand::Unit), Ty::Unit))
                }
                RootEffect::Stdout => {
                    let Some(arg) = arg_ops.into_iter().next() else {
                        return Err(outside(
                            format_args!("`Stdout.{op_name}` without its operand"),
                            span,
                        ));
                    };
                    let (ptr, len) = match op_name {
                        "write" => {
                            let len = self.str_len_op(arg.clone());
                            (arg, len)
                        }
                        _ => self.view_parts(arg),
                    };
                    self.rt(None, RtFn::Stdout, vec![ptr, len]);
                    Ok((Some(Operand::Unit), Ty::Unit))
                }
                RootEffect::Alloc | RootEffect::Free => {
                    self.lower_storage_op(&cb.id, cb.ptr, op_name, arg_ops, op_ret, span)
                }
                RootEffect::Env => self.lower_env_op(op_name, arg_ops, op_ret, span),
                RootEffect::Stdin => {
                    let [buf] = <[Operand; 1]>::try_from(arg_ops)
                        .map_err(|_| Outside::at("a `Stdin` op takes one operand", span))?;
                    let line = match op_name {
                        "read" => 0,
                        "read_line" => 1,
                        _ => return Err(outside(format_args!("`Stdin.{op_name}`"), span)),
                    };
                    let rm = self.cx.mir_ty(&op_ret, span)?;
                    let dst = self.new_local(rm);
                    let out = self.addr_of_place(Place::local(dst, rm));
                    let (b, cap) = self.view_parts(buf);
                    let line = Operand::Fixed(IntTy::I8, line);
                    self.rt(None, RtFn::StdinRead, vec![b, cap, line, out]);
                    Ok((Some(Operand::local(dst, rm)), op_ret))
                }
                RootEffect::Terminal => {
                    if let "columns" | "rows" = op_name {
                        let rows = Operand::Fixed(IntTy::I8, i128::from(op_name == "rows"));
                        let usize_t = MirTy::Fixed(IntTy::Usize);
                        let n = self.rt_value(usize_t, RtFn::TerminalSize, vec![rows]);
                        return Ok((Some(n), Ty::Fixed(IntTy::Usize)));
                    }
                    let fd = match op_name {
                        "stdin" => 0,
                        "stdout" => 1,
                        "stderr" => 2,
                        _ => return Err(outside(format_args!("`Terminal.{op_name}`"), span)),
                    };
                    let fd = Operand::Fixed(IntTy::I8, fd);
                    let is = self.rt_value(MirTy::Bool, RtFn::IsTerminal, vec![fd]);
                    Ok((Some(is), Ty::Bool))
                }
                RootEffect::Exit => {
                    // As the root `Throw`: the code goes in `main`'s exit slot, which the unwind
                    // names, and every guard on the way out runs (W-Root clause 4).
                    let code = arg_ops
                        .into_iter()
                        .next()
                        .ok_or_else(|| Outside::at("`Exit.exit` takes a code", span))?;
                    let ptr_loc = self.temp_local(MirTy::Ptr, Rvalue::Use(cb.ptr.clone()));
                    let slot_place = Place::deref(ptr_loc, MirTy::Fixed(IntTy::U8));
                    self.assign(slot_place, Rvalue::Use(code));
                    self.check_unw(ptr_loc)?;
                    self.emit_unreachable();
                    Ok((None, Ty::Never))
                }
                RootEffect::Cpu => {
                    let f = Feature::of_op(op_name)
                        .ok_or_else(|| Outside::at(format!("`Cpu.{op_name}`"), span))?;
                    let has = self.temp(MirTy::Bool, Rvalue::CpuHas(f));
                    Ok((Some(has), Ty::Bool))
                }
                RootEffect::Threads => self.lower_threads_op(op_name, arg_ops, op_ret, span),
                RootEffect::Lock | RootEffect::Reactor | RootEffect::Sys | RootEffect::Loopback => {
                    Err(outside(format_args!("root `{eff}`"), span))
                }
            },
            CapId::ArenaAlloc(_) | CapId::PoolAlloc(_) | CapId::ArenaFree(_) => {
                self.lower_storage_op(&cb.id, cb.ptr, op_name, arg_ops, op_ret, span)
            }
            CapId::Opaque(_) => unreachable!("an opaque capability's op left the slice above"),
            CapId::User(inst) => {
                let handler = &inst.handler;
                let hdecl = self
                    .cx
                    .idx
                    .handler(handler)
                    .ok_or_else(|| format!("unknown handler `{handler}`"))?;
                let cl = hdecl
                    .clauses
                    .iter()
                    .find(|c| c.op == op_name)
                    .ok_or_else(|| format!("handler `{handler}` has no clause `{op_name}`"))?;
                // An explicit `alloc`, `free` or `resize` of a user allocator.
                if let EffectKey::Root(RootEffect::Alloc | RootEffect::Free) = inst.effect
                    && let Some(op) = [ALLOC_OP, FREE_OP, RESIZE_OP]
                        .into_iter()
                        .find(|o| *o == op_name)
                {
                    let cid = cb.id.clone();
                    self.note_alloc(op, &cid, span);
                }
                let res = if self.cx.kinds.kind(cl).suspends() {
                    let inst = inst.clone();
                    self.lower_suspending_perform(
                        hdecl,
                        &inst,
                        cl,
                        &op_ret,
                        cb.ptr,
                        arg_ops,
                        cb.shielded,
                        span,
                    )?
                } else {
                    // Run here, inside the `shield` this is in: what it suspends on is too.
                    let inst = match cb.shielded {
                        true => &self.cx.covered(inst),
                        false => inst,
                    };
                    self.invoke_user_clause(
                        hdecl, inst, cl, op_decl, &op_ret, cb.ptr, arg_ops, span, &closures,
                    )?
                };
                let rty = if matches!(cl.kind, Kind::Raise | Kind::Terminal) {
                    Ty::Never
                } else {
                    op_ret
                };
                Ok((res, rty))
            }
        }
    }

    /// The root `Env`'s `arg(i, b)`, `var(name, b)`, `var_at(i, b)` and `program(b)` (W-Root
    /// clause 4): the runtime copies the snapshot's bytes into `b`, the last operand, and fills
    /// the `Result<usize, Int>` local (tag, value).
    fn lower_env_op(
        &mut self,
        op_name: &str,
        mut arg_ops: Vec<Operand>,
        op_ret: Ty,
        span: Span,
    ) -> Res<(Option<Operand>, Ty)> {
        let buf = (arg_ops.pop()).ok_or_else(|| Outside::at("an `Env` op takes a buffer", span))?;
        let rm = self.cx.mir_ty(&op_ret, span)?;
        let dst = self.new_local(rm);
        let out = self.addr_of_place(Place::local(dst, rm));
        let (b, cap) = self.view_parts(buf);
        let (f, args) = match (op_name, <[Operand; 1]>::try_from(arg_ops)) {
            ("arg", Ok([key])) => (RtFn::EnvArg, vec![key, b, cap, out]),
            ("var_at", Ok([key])) => (RtFn::EnvVarAt, vec![key, b, cap, out]),
            ("var", Ok([key])) => {
                let (name, n) = self.view_parts(key);
                (RtFn::EnvVar, vec![name, n, b, cap, out])
            }
            // The checker gave `program` no operand but its buffer.
            ("program", Err(_)) => (RtFn::EnvProgram, vec![b, cap, out]),
            _ => return Err(outside(format_args!("`Env.{op_name}`"), span)),
        };
        self.rt(None, f, args);
        Ok((Some(Operand::local(dst, rm)), op_ret))
    }

    /// The root `Threads`' ops (W-Root clause 10) but `start`, which `par` alone performs.
    fn lower_threads_op(
        &mut self,
        op_name: &str,
        arg_ops: Vec<Operand>,
        op_ret: Ty,
        span: Span,
    ) -> Res<(Option<Operand>, Ty)> {
        let which = match op_name {
            "name_errno" => 0,
            "pin_errno" => 1,
            "cpus_errno" => 2,
            "stack_size" => {
                self.rt(None, RtFn::StackSize, arg_ops);
                return Ok((Some(Operand::Unit), Ty::Unit));
            }
            "threads_refused" | "cpu_quota" => {
                let f = match op_name {
                    "cpu_quota" => RtFn::CpuQuota,
                    _ => RtFn::ThreadsRefused,
                };
                let n = self.rt_value(MirTy::Fixed(IntTy::Usize), f, vec![]);
                return Ok((Some(n), op_ret));
            }
            _ => return Err(outside(format_args!("`Threads.{op_name}`"), span)),
        };
        let [b] = <[Operand; 1]>::try_from(arg_ops)
            .map_err(|_| Outside::at("an op of `Threads` takes one operand", span))?;
        let rm = self.cx.mir_ty(&op_ret, span)?;
        let dst = self.new_local(rm);
        let out = self.addr_of_place(Place::local(dst, rm));
        let (ptr, len) = self.view_parts(b);
        let which = Operand::Fixed(IntTy::I8, which);
        self.rt(None, RtFn::Thread, vec![which, ptr, len, out]);
        Ok((Some(Operand::local(dst, rm)), op_ret))
    }

    pub(super) fn lower_with_lock(
        &mut self,
        m_expr: &'p Expr,
        f_expr: &'p Expr,
        span: Span,
    ) -> Res<(Option<Operand>, Ty)> {
        let Lowered {
            op: Some(mop),
            ty: mty,
            ..
        } = self.lower_expr_full(m_expr, None)?
        else {
            return Ok((None, Ty::Unit));
        };
        let elem_ty = match mty {
            Ty::Borrow(_, inner, _) => match *inner {
                Ty::Mutex(t) => *t,
                other => {
                    return Err(Outside::at(
                        format!("`with_lock` on non-mutex `{other}`"),
                        span,
                    ));
                }
            },
            other => {
                return Err(Outside::at(
                    format!("`with_lock` on non-mutex `{other}`"),
                    span,
                ));
            }
        };
        let Lowered {
            op: Some(fop),
            ty: fty,
            closure: fclos,
            ..
        } = self.lower_expr_full(f_expr, None)?
        else {
            return Ok((None, Ty::Unit));
        };
        let ret_ty = match fty {
            Ty::Fn(f) => f.ret,
            other => return Err(Outside::at(format!("`with_lock` callback `{other}`"), span)),
        };
        let elem_mty = self.cx.mir_ty(&elem_ty, span)?;
        let m = self.cx.ensure_mutex_layout(&elem_ty, elem_mty);
        let m_ptr = self.temp_local(MirTy::Ptr, Rvalue::Use(mop));
        let lock_place = Place::field_of_ptr(m_ptr, m, 0, MirTy::Int);
        let val_place = Place::field_of_ptr(m_ptr, m, 1, elem_mty);
        let word = self.addr_of_place(lock_place);
        self.rt(None, RtFn::LockAcquire, vec![word.clone()]);
        let val_ptr = self.addr_of_place(val_place);

        let ret_mty = self.cx.mir_ty(&ret_ty, span)?;
        let dst = self.new_local(ret_mty);
        let unw = self.new_local(MirTy::Ptr);
        if let Some(clos) = fclos {
            let env_addr = self.closure_env(&clos, fop.clone())?;
            self.push_stmt(MirStmt::Call {
                dst: Place::local(dst, ret_mty),
                callee: Callee::Fn(clos.func),
                ret: RetShape::Fallible { unw },
                args: vec![env_addr, val_ptr],
            });
        } else {
            self.push_stmt(MirStmt::Call {
                dst: Place::local(dst, ret_mty),
                callee: Callee::Closure(fop),
                ret: RetShape::Fallible { unw },
                args: vec![val_ptr],
            });
        }
        self.rt(None, RtFn::LockRelease, vec![word]);
        self.check_unw(unw)?;
        if ret_ty == Ty::Never {
            self.emit_unreachable();
            return Ok((None, Ty::Never));
        }
        Ok((Some(Operand::local(dst, ret_mty)), ret_ty))
    }

    /// A call of `dyn` box `vb` (`callee`, the box or a borrow of it) through its signature's
    /// dispatcher for the capabilities supplied here. With `frame` (R-FrameAlloc clause 12: it
    /// may suspend), it takes a frame chunk of the `Alloc` it supplies, the dispatcher's frame
    /// where the frame pass finds the dispatch recursive, and gives it back after, as the
    /// interpreter does at every such call.
    pub(super) fn call_dyn(
        &mut self,
        (callee, frame): (&str, bool),
        vb: &VarBinding,
        caps: &'p [CapArg],
        args: &'p [Expr],
        span: Span,
    ) -> Res<(Option<Operand>, Ty, Option<LocalId>)> {
        let ty = self.subst_ty(&vb.ty);
        let (fty, borrowed) = match &ty {
            Ty::Dyn(_, _, _, f) => (f.clone(), false),
            Ty::Borrow(_, t, _) => match &**t {
                Ty::Dyn(_, _, _, f) => (f.clone(), true),
                _ => return Err(format!("`{callee}` is not callable").into()),
            },
            _ => return Err(format!("`{callee}` is not callable").into()),
        };
        let place = self.var_place(vb)?;
        let block = if borrowed {
            let p = self.temp_local(MirTy::Ptr, Rvalue::Use(Operand::Place(place)));
            self.temp(
                MirTy::Ptr,
                Rvalue::Use(Operand::Place(Place::deref(p, MirTy::Ptr))),
            )
        } else {
            self.temp(MirTy::Ptr, Rvalue::Use(Operand::Place(place)))
        };
        let mut full = vec![block];
        let mut cids = Vec::with_capacity(caps.len());
        let mut shielded = Vec::new();
        for (i, c) in caps.iter().enumerate() {
            let (cid, cptr) = self.site_cap(c, span)?;
            if self.cap_arg_shielded(c) {
                shielded.push(i);
            }
            cids.push(cid);
            full.push(cptr);
        }
        let mut arg_tys = Vec::with_capacity(args.len());
        self.hold_operands();
        for (a, pt) in args.iter().zip(&fty.params) {
            let Lowered {
                op: Some(op),
                ty: aty,
                ..
            } = self.lower_expr_full(a, Some(pt))?
            else {
                self.take_operands();
                return Ok((None, fty.ret.clone(), None));
            };
            self.hold_operand(&op, &aty);
            full.push(op);
            arg_tys.push(aty);
        }
        self.take_operands();
        let mut reg_map: BTreeMap<String, String> = BTreeMap::new();
        for (slot, r) in cap_param_regions(&fty.caps, &cids) {
            reg_map.entry(slot).or_insert(r);
        }
        for (pt, aty) in fty.params.iter().zip(&arg_tys) {
            collect_region_pairs(pt, aty, &mut reg_map);
        }
        let rty =
            (fty.ret).map_regions(&|r| reg_map.get(r).cloned().unwrap_or_else(|| r.to_string()));
        let rmty = self.cx.mir_ty(&rty, span)?;
        // Per region position, this code's pool of the region the call fixes there.
        let pools: Vec<Operand> = (super::super::dynbox::dyn_regions(&fty).iter())
            .map(|r| reg_map.get(r).unwrap_or(r))
            .map(|r| match self.pool_places.get(r).cloned() {
                Some(p) => self.addr_of_place(p),
                None => Operand::NullPtr,
            })
            .collect();
        let key = self.dyn_key(&fty.caps, pools.len(), &fty.params, &fty.ret, span)?;
        full.splice(1 + caps.len()..1 + caps.len(), pools);
        let alloc = (fty.caps.iter()).position(|c| self.cx.idx.role(&c.effect) == Role::Alloc);
        let chunk = match alloc {
            Some(j) if frame && cids[j] != CapId::Root(RootEffect::Alloc) => {
                let (backing, env) = self.backing_pair(&cids[j], &full[1 + j], span)?;
                let dst = self.new_local(MirTy::Ptr);
                self.push_stmt(MirStmt::FrameChunk {
                    dst,
                    backing: backing.clone(),
                    env: env.clone(),
                });
                Some((backing, env, Operand::local(dst, MirTy::Ptr)))
            }
            _ => None,
        };
        let func = self.cx.dyn_dispatcher(key, (cids, shielded))?;
        let (dst, unw) = self.call_fallible(rmty, Callee::Fn(func), full);
        if let Some((backing, env, fp)) = chunk {
            let layout = crate::native::passes::frame::chunk_layout();
            let args = [backing, env, fp].into_iter().chain(layout);
            self.rt(None, RtFn::FrameChunkFree, args.collect());
        }
        Ok((Some(Operand::local(dst, rmty)), rty, Some(unw)))
    }
}

/// The body of the closure literal argument `e`'s value is: `e`, or the tail of the blocks it
/// is (R-Held clause 4), whose `copy` captures a `held` argument copies.
fn held_literal(e: &Expr) -> Option<crate::syntax::BlockId> {
    match &e.kind {
        ExprKind::Closure { body, .. } => Some(body.id),
        ExprKind::Block(b) => b.tail.as_deref().and_then(held_literal),
        _ => None,
    }
}
