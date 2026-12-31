//! `with`: handler installation, the body and `finally` functions a handler that drives continuations runs.

use super::*;
use std::ops::ControlFlow;

use crate::syntax::Child;

/// A `with` body's function as its caller sees it: the arguments its call passes, the body's
/// type, the slots of its structured exits, and the closure literal its value is.
struct WithBody {
    args: Vec<Operand>,
    ty: Ty,
    exits: Vec<WithExitSlot>,
    closure: Option<ClosureInfo>,
}

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    /// A `with`. The prelude's `Widest` supplies `Isa` at the widest level the CPU has
    /// (systems.md §18.4 "Dispatch without a `Cpu`"): one installation per level of
    /// `Level::WIDEST`, each behind the runtime's answer for the level's features and each its
    /// own instance, so what the body calls with the capability is compiled for that level; the
    /// last, behind no test, for the build's baseline. The emitter folds a test the build's
    /// target or the function's own features answer.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_with(
        &mut self,
        cap_binder: &str,
        handler_name: &str,
        targs: &'p [(Ty, Span)],
        caps: &'p [CapArg],
        args: &'p [Expr],
        body: &'p Block,
        span: Span,
        checked: Option<Ty>,
    ) -> ExprRes {
        let widest = (self.cx.idx.handler(handler_name)).is_some_and(crate::prelude::is_widest);
        if !widest {
            return self.lower_with_at(
                cap_binder,
                handler_name,
                targs,
                caps,
                args,
                body,
                span,
                checked,
                0,
            );
        }
        // The installer is never inlined: the baseline's arm inlines its callee whole, so a
        // caller would take it all to save a call (a `find` with a near-hit test before its
        // installer, called a hit every 45 bytes, ran 1.6 instructions a byte for its 0.85).
        // A size mark, not a correctness one: the user's hint on the installer wins.
        if self.inline == Inline::Auto {
            self.inline = Inline::Never;
        }
        // The runtime detects x86-64's features alone, so another target has only the baseline.
        let levels: &[Level] = match cfg!(target_arch = "x86_64") {
            true => &Level::WIDEST,
            false => &[],
        };
        let join_bb = self.new_block();
        let mut arms = Vec::with_capacity(levels.len() + 1);
        let mut res_ty = Ty::Never;
        let arms_of = levels.iter().map(|&l| (l.features(), level_bits(l)));
        for (tests, isa) in arms_of.chain([(&[][..], 0)]) {
            // The baseline's arm, the last, is behind no test; a level's tests its own features,
            // whose detection includes what they include (`Avx2`'s, `Sse42`).
            let next_bb = (isa != 0).then(|| self.new_block());
            if let Some(next_bb) = next_bb {
                for &f in tests {
                    let has = self.temp(MirTy::Bool, Rvalue::CpuHas(f));
                    let ok_bb = self.new_block();
                    self.branch(has, ok_bb, next_bb);
                    self.cur = Some(ok_bb);
                }
            }
            let Lowered { op, ty, .. } = self.lower_with_at(
                cap_binder,
                handler_name,
                targs,
                caps,
                args,
                body,
                span,
                checked.clone(),
                isa,
            )?;
            if ty != Ty::Never {
                res_ty = ty;
            }
            arms.push((self.cur, op));
            self.cur = next_bb;
        }
        let res = self.join_arms(arms, &res_ty, join_bb, span)?;
        Ok(Lowered::of(res, res_ty))
    }

    /// `lower_with` for one installation, which proved the CPU features `isa` (`Feature::bit`s;
    /// a `Widest` arm's level, else none).
    #[allow(clippy::too_many_arguments)]
    fn lower_with_at(
        &mut self,
        cap_binder: &str,
        handler_name: &str,
        targs: &'p [(Ty, Span)],
        caps: &'p [CapArg],
        args: &'p [Expr],
        body: &'p Block,
        span: Span,
        checked: Option<Ty>,
        isa: u8,
    ) -> ExprRes {
        let hdecl = self
            .cx
            .idx
            .handler(handler_name)
            .ok_or_else(|| Outside::at(format!("unknown handler `{handler_name}`"), span))?;
        let inst_targs: Vec<Ty> = targs.iter().map(|(t, _)| self.subst_ty(t)).collect();
        let key_targs: Vec<Ty> = inst_targs.iter().map(Ty::erase_regions).collect();
        let h_tsub = subst_for(&hdecl.tparams, &inst_targs);
        let mut cap_ids = Vec::with_capacity(caps.len());
        let mut cap_ptrs = Vec::with_capacity(caps.len());
        let mut shielded = Vec::new();
        for (i, c) in caps.iter().enumerate() {
            let (cid, cptr) = self.site_cap(c, span)?;
            if self.cap_arg_shielded(c) {
                shielded.push(i);
            }
            cap_ids.push(cid);
            cap_ptrs.push(cptr);
        }
        // A feature handler's installation asks the root's `Cpu` and halts where the CPU lacks
        // the feature (systems.md §18.4); the handler has no clause, so nothing else runs. The
        // emitter folds the test to `true` where the build's target has the feature.
        if let Some(f) = Feature::of_handler(hdecl) {
            let has = self.temp(MirTy::Bool, Rvalue::CpuHas(f));
            let (ok_bb, lacks_bb) = (self.new_block(), self.new_block());
            self.branch_hint(has, ok_bb, lacks_bb, BranchHint::ElseCold);
            self.cur = Some(lacks_bb);
            self.terminate(Terminator::Halt(Operand::Str(f.lacked())));
            self.cur = Some(ok_bb);
        }

        let mut field_ops = Vec::with_capacity(args.len());
        let mut field_tys = Vec::with_capacity(args.len());
        // A region owner field owns the instance's `_` (R-Home clause 15).
        let mut state_region = None;
        // Each pool moved into an owner field, by the region its argument brought.
        let mut moved_pools = Vec::new();
        self.hold_operands();
        for (a, p) in args.iter().zip(&hdecl.fields) {
            let exp_ft = p.ty.subst_ty(&h_tsub);
            let Lowered {
                op: Some(op),
                ty,
                region_id,
                ..
            } = self.lower_expr_full(a, Some(&exp_ft))?
            else {
                self.take_operands();
                return Ok(Lowered::of(None, Ty::Unit));
            };
            self.hold_operand(&op, &ty);
            if matches!(p.ty, Ty::Owner(..)) {
                if let (Ty::Owner(RegionClass::Pool, ..), Some(r)) = (&p.ty, &region_id) {
                    moved_pools.push((r.clone(), p));
                }
                if state_region.is_none() {
                    state_region = region_id;
                }
            }
            field_ops.push(op);
            field_tys.push(ty);
        }
        self.take_operands();

        let has_fallible = hdecl.clauses.iter().any(|c| c.kind == Kind::Fallible);
        let suspends = self.cx.handler_drives(hdecl);
        // A task-making clause may resume or cancel a task while the body is being lowered.
        let tasks = suspends && makes_tasks(hdecl);
        // A fallible clause's abort and a task's drive store the answer before the body is
        // lowered; otherwise the body's lowering gives an abstract answer its type.
        let answer = match checked {
            Some(t) => {
                let m = self.cx.mir_ty(&t, span)?;
                Some((t, m))
            }
            None if has_fallible || tasks => {
                return Err(outside(
                    "a `with` whose answer is an enclosing clause's abstract answer",
                    span,
                ));
            }
            None => None,
        };
        let ans_mty = answer.as_ref().filter(|_| has_fallible).map(|(_, m)| *m);

        let mut frame_sname = self.cx.handler_frame(hdecl, &key_targs, ans_mty)?;
        let frame_mty = MirTy::Struct(frame_sname);
        let frame_loc = self.new_local(frame_mty);
        let frame_ptr = self.temp_local(
            MirTy::Ptr,
            Rvalue::AddrOf(Place::local(frame_loc, frame_mty)),
        );

        for (p, op) in hdecl.fields.iter().zip(field_ops) {
            let f = HField::State(&p.name);
            let fplace = self.frame_field_place(frame_ptr, frame_sname, f)?;
            self.assign(fplace, Rvalue::Use(op));
        }
        for (cp, ptr) in hdecl.caps.iter().zip(cap_ptrs) {
            let f = HField::Cap(&cp.name);
            let fplace = self.frame_field_place(frame_ptr, frame_sname, f)?;
            self.assign(fplace, Rvalue::Use(ptr));
        }

        let allocator = self.cx.idx.role(&hdecl.effect).allocator();
        // The handler's region slots as this installation fixes them (R-Home clauses 4, 14,
        // 15), as a call fixes its callee's: an owner field owns `_`; else its capabilities
        // first, then its fields, else the installer's `_`.
        let mut regions = BTreeMap::new();
        if let Some(r) = state_region.filter(|_| !allocator) {
            regions.insert(AMBIENT.to_string(), r);
        }
        for (slot, r) in cap_param_regions(&hdecl.caps, &cap_ids) {
            regions.entry(slot).or_insert(r);
        }
        for (p, t) in hdecl.fields.iter().zip(&field_tys) {
            collect_region_pairs(&p.ty, t, &mut regions);
        }
        if let Some(r) = self.reg_subst.get(AMBIENT) {
            regions.entry(AMBIENT.into()).or_insert_with(|| r.clone());
        }
        // No pool moves while the instance, which borrows it, is installed (R-Escape).
        let mut pools = Vec::new();
        for (i, r) in self.cx.state_pools(hdecl).iter().enumerate() {
            let at = regions.get(r).unwrap_or(r);
            if let Some(pool) = self.pool_places.get(at).cloned() {
                let addr = self.addr_of_place(pool);
                let fplace = self.frame_field_place(frame_ptr, frame_sname, HField::Pool(i))?;
                self.assign(fplace, Rvalue::Use(addr));
                pools.push(i);
            }
        }
        let region = if allocator {
            match &hdecl.attrs.region_from {
                Some(from) => hdecl
                    .caps
                    .iter()
                    .position(|c| c.name == *from)
                    .and_then(|pos| cap_ids[pos].region()),
                None => Some(self.fresh_region(cap_binder)),
            }
        } else if self.cx.idx.carries_region(&hdecl.effect) {
            regions.get(AMBIENT).cloned()
        } else {
            None
        };

        self.note_par_handler(hdecl, frame_sname);
        let body_fn_sym = self.cx.fresh_sym(&format!(
            "with_body.{}",
            mangle_inst(&hdecl.name, &key_targs)
        ));
        let inst_args: Vec<Ty> = (hdecl.effect_args.iter())
            .map(|(t, _)| {
                t.map_regions(&|r| regions.get(r).cloned().unwrap_or_else(|| r.to_string()))
                    .subst_ty(&h_tsub)
            })
            .collect();
        let eff_args: Vec<Ty> = inst_args.iter().map(Ty::erase_regions).collect();
        let arena_regs = self.arena_regs(&inst_targs);
        let inst = self.cx.intern(HandlerInst {
            handler: hdecl.name.clone(),
            targs: inst_targs.clone(),
            arena_regs,
            effect: EffectKey::of(self.cx.idx, &hdecl.effect, &eff_args),
            caps: cap_ids.clone(),
            pools,
            ans: ans_mty,
            region,
            args: inst_args,
            site: suspends.then(|| body_fn_sym.clone()),
            shielded,
            in_shield: false,
            covered: false,
            isa,
        });
        let user_cid = CapId::User(inst.clone());
        let frame_ptr_op = Operand::local(frame_ptr, MirTy::Ptr);
        // A clause lowered with the body may resume or cancel a continuation of it (a task, or the
        // body a `tail` clause resumes where it is performed), so the drive is known before the
        // body is lowered, with the frame the body has if it exits no structured way.
        if suspends && let Some((ans_ty, ans_mty)) = &answer {
            let d = DriveCtx {
                hdecl,
                inst: inst.clone(),
                frame: frame_sname,
                body_fn: body_fn_sym.clone(),
                ans_ty: ans_ty.clone(),
                ans_mty: *ans_mty,
                outward: self.body_may_suspend_outward(args, body),
                tasks,
                exits: false,
            };
            self.cx.drives.insert(body_fn_sym.clone(), d);
        }
        // An owner moved into the state lives in the frame from here: its region's pool is the
        // field, not the local it moved out of, for the body as for the clauses
        // (`bind_frame_caps`), so a handle a clause made is read in its own pool. So are the
        // owners an owned struct in a field holds (R-Home clause 15), by its home.
        let saved = (self.pool_places.clone(), self.arena_places.clone());
        for (r, p) in moved_pools {
            let fplace = self.frame_field_place(frame_ptr, frame_sname, HField::State(&p.name))?;
            self.relocate_pool(r, fplace, true);
        }
        for (p, t) in hdecl.fields.iter().zip(&field_tys) {
            if self.reaches_home_owner(t) {
                let f = HField::State(&p.name);
                let fplace = self.frame_field_place(frame_ptr, frame_sname, f)?;
                self.note_held_owner_fields(t, fplace, true);
            }
        }
        let built = self.build_with_body_fn(
            body_fn_sym.clone(),
            cap_binder,
            &user_cid,
            body,
            answer.as_ref().map(|(t, _)| t),
            span,
        );
        (self.pool_places, self.arena_places) = saved;
        let WithBody {
            args: body_call_args,
            ty: body_res_ty,
            exits: body_exit_slots,
            closure: body_clos,
        } = built?;
        // The body's own type names its regions as lowering binds them. A `with` checked `!`
        // never completes, though its body may lower to another type: an operand of type `!`
        // ended the body's path inside a larger expression (R-Escape clause 12).
        let (final_ty, final_mty) = match answer {
            Some((Ty::Never, m)) => (Ty::Never, m),
            _ if body_res_ty != Ty::Never => {
                let m = self.cx.mir_ty(&body_res_ty, span)?;
                if answer.as_ref().is_some_and(|(_, a)| *a != m) {
                    return Err(outside(
                        format_args!(
                            "a `with` body lowered to `{body_res_ty}`, not its checked type"
                        ),
                        span,
                    ));
                }
                (body_res_ty, m)
            }
            Some(a) => a,
            None => (Ty::Never, MirTy::Unit),
        };

        let mut full_body_args = vec![frame_ptr_op.clone()];
        full_body_args.extend(body_call_args);

        let (body_dst, body_code, body_unw, after_catch_bb) = if suspends {
            // A task-making clause was lowered with the body, before its exits were known.
            if tasks && !body_exit_slots.is_empty() {
                return Err(outside(
                    "a structured exit out of a task-making `with` body",
                    span,
                ));
            }
            if !body_exit_slots.is_empty() && self.cx.drive_reads.borrow().contains(&body_fn_sym) {
                return Err(outside(
                    "a structured exit out of a `with` body whose clause drives it while it is lowered",
                    span,
                ));
            }
            let exits = !body_exit_slots.is_empty();
            if exits {
                frame_sname = self.cx.exit_frame_struct(frame_sname)?;
                self.locals[frame_loc.0 as usize] = MirTy::Struct(frame_sname);
            }
            let d = DriveCtx {
                hdecl,
                inst: inst.clone(),
                frame: frame_sname,
                body_fn: body_fn_sym.clone(),
                ans_ty: final_ty.clone(),
                ans_mty: final_mty,
                outward: self.body_may_suspend_outward(args, body),
                tasks: makes_tasks(hdecl),
                exits,
            };
            self.cx.drives.insert(body_fn_sym.clone(), d.clone());
            self.cx.mark_fn(&body_fn_sym, FnRoles::FORCED);
            let mut init = vec![
                (HField::Req, Operand::Int(0)),
                (HField::Tail, Operand::Bool(false)),
                (HField::TCancel, Operand::Bool(false)),
                (HField::Cancel, Operand::Bool(false)),
                (HField::Shield, Operand::Bool(false)),
            ];
            if d.exits {
                init.push((HField::Exit, Operand::Int(0)));
            }
            if d.tasks && self.cx.groups.running {
                init.push((HField::Running, Operand::NullPtr));
            }
            for (f, v) in init {
                let p = self.frame_field_place(frame_ptr, frame_sname, f)?;
                self.assign(p, Rvalue::Use(v));
            }
            let bty = MirTy::Struct(self.cx.layouts.frame(&body_fn_sym));
            let bf = self.new_local(bty);
            let bfp = self.addr_of_place(Place::local(bf, bty));
            if d.tasks {
                let p = self.frame_field_place(frame_ptr, frame_sname, HField::Body)?;
                self.assign(p, Rvalue::Use(bfp.clone()));
            }
            self.push_stmt(MirStmt::StepStart {
                func: body_fn_sym,
                frame: bfp.clone(),
                args: full_body_args,
                linked: false,
            });
            let out = self.emit_drive(&d, frame_ptr, bfp, (false, false), None)?;
            self.emit_drive_catch(&d, frame_ptr, &out, true)?;
            let after_catch_bb = self.new_block();
            self.terminate(Terminator::Goto(after_catch_bb));
            (out.dst, out.code, out.unw, after_catch_bb)
        } else {
            let body_dst = self.new_local(final_mty);
            let body_code = self.new_local(MirTy::Int);
            let body_unw = self.new_local(MirTy::Ptr);
            self.push_stmt(MirStmt::Call {
                dst: Place::local(body_dst, final_mty),
                callee: Callee::Fn(body_fn_sym),
                ret: RetShape::WithBody {
                    code: body_code,
                    unw: body_unw,
                },
                args: full_body_args,
            });

            let caught_bb = self.new_block();
            let after_catch_bb = self.new_block();
            let is_mine = self.temp_local(
                MirTy::Bool,
                Rvalue::Binary(
                    crate::syntax::BinOp::Eq,
                    Operand::local(body_unw, MirTy::Ptr),
                    frame_ptr_op.clone(),
                ),
            );
            self.branch_cold(
                Operand::local(is_mine, MirTy::Bool),
                caught_bb,
                after_catch_bb,
            );

            self.cur = Some(caught_bb);
            self.assign(
                Place::local(body_unw, MirTy::Ptr),
                Rvalue::Use(Operand::NullPtr),
            );

            let ans = (&final_ty, &final_mty);
            let has_ans = ans_mty.is_some();
            self.emit_raise_catch(
                hdecl,
                &inst,
                frame_sname,
                frame_ptr,
                ans,
                has_ans,
                body_dst,
                body_unw,
            )?;
            if self.cur.is_some() {
                self.terminate(Terminator::Goto(after_catch_bb));
            }
            (body_dst, body_code, body_unw, after_catch_bb)
        };
        self.cur = Some(after_catch_bb);
        if let Some(fb) = &hdecl.finally {
            let fin_sym = self.build_finally_fn(hdecl, &inst, fb)?;
            let args = vec![frame_ptr_op.clone()];
            let (_, fin_unw) = self.call_fallible(MirTy::Unit, Callee::Fn(fin_sym), args);
            let fin_aborted_bb = self.new_block();
            let fin_done_bb = self.new_block();
            self.branch_cold(
                Operand::local(fin_unw, MirTy::Ptr),
                fin_aborted_bb,
                fin_done_bb,
            );
            self.cur = Some(fin_aborted_bb);
            self.assign(
                Place::local(body_unw, MirTy::Ptr),
                Rvalue::Use(Operand::local(fin_unw, MirTy::Ptr)),
            );
            // A body `finally` resumed left past the `with`: the rest of `finally` was skipped
            // and the exit continues (W-Exit clause 6).
            if suspends && !body_exit_slots.is_empty() {
                let is_mine = self.temp_local(
                    MirTy::Bool,
                    Rvalue::Binary(
                        BinOp::Eq,
                        Operand::local(fin_unw, MirTy::Ptr),
                        frame_ptr_op.clone(),
                    ),
                );
                let exit_bb = self.new_block();
                self.branch(Operand::local(is_mine, MirTy::Bool), exit_bb, fin_done_bb);
                self.cur = Some(exit_bb);
                let ex = self.frame_field_place(frame_ptr, frame_sname, HField::Exit)?;
                self.assign(
                    Place::local(body_code, MirTy::Int),
                    Rvalue::Use(Operand::Place(ex.clone())),
                );
                self.assign(ex, Rvalue::Use(Operand::Int(0)));
                self.assign(
                    Place::local(body_unw, MirTy::Ptr),
                    Rvalue::Use(Operand::NullPtr),
                );
            }
            self.terminate(Terminator::Goto(fin_done_bb));
            self.cur = Some(fin_done_bb);
        } else {
            for f in &hdecl.fields {
                let fty = f.ty.subst_ty(&h_tsub);
                for s in self.state_release(frame_ptr, frame_sname, f, &fty)? {
                    self.push_stmt(s);
                }
            }
        }
        self.check_unw(body_unw)?;
        if !body_exit_slots.is_empty() {
            let normal_bb = self.new_block();
            let mut targets = Vec::with_capacity(body_exit_slots.len());
            let mut exit_bbs = Vec::with_capacity(body_exit_slots.len());
            for slot in &body_exit_slots {
                let ebb = self.new_block();
                targets.push((slot.code, ebb));
                exit_bbs.push((slot.clone(), ebb));
            }
            self.terminate(Terminator::Switch {
                discr: Operand::local(body_code, MirTy::Int),
                targets,
                otherwise: normal_bb,
            });
            for (slot, ebb) in exit_bbs {
                self.cur = Some(ebb);
                let val = slot
                    .caller_local
                    .map(|lid| (Operand::local(lid, slot.mty), slot.ty.clone()));
                self.emit_structured_exit(slot.key, val, span)?;
            }
            self.cur = Some(normal_bb);
        }
        if final_ty == Ty::Never {
            self.emit_unreachable();
            return Ok(Lowered::of(None, Ty::Never));
        }
        Ok(Lowered {
            op: Some(Operand::local(body_dst, final_mty)),
            ty: final_ty,
            region_id: None,
            closure: body_clos,
        })
    }

    fn build_with_body_fn(
        &mut self,
        sym: String,
        cap_binder: &str,
        user_cid: &CapId,
        body: &'p Block,
        with_ty: Option<&Ty>,
        span: Span,
    ) -> Res<WithBody> {
        let mut vis = self.visible();
        // The body is passed only the capabilities it can reach; the rest stay bound in it,
        // pruned, for what reads every capability in scope.
        self.prune_caps(&mut vis.caps, user_cid, body);
        // A `with` body is its unit's code: on a suspending recursion its frame comes from the
        // unit's frame capability, which it is passed among the visible ones.
        if let Some(cid) = self.frame_cap.clone()
            && let Some(k) = vis.caps.iter().position(|(_, cb)| cb.id == cid)
        {
            let k = (vis.caps[..k].iter()).filter(|(_, cb)| !cb.pruned).count();
            let src = self
                .cx
                .frame_src_of(&cid, 1 + vis.vars.len() + k, Vec::new())?;
            self.cx.frame_srcs.insert(sym.clone(), src);
        }
        let mut call_args = self.visible_operands(&vis, false)?;
        // Each word of a closure environment made outside the body that holds a pool the body
        // reaches, by its address: the body stores a pool it moves there too, as this unit
        // does its own literals' (`relocate_pool`, decision 14515).
        let words: Vec<(String, Place)> = (self.pool_envs.iter())
            .filter(|(r, _)| vis.pools.iter().any(|(p, _)| p == r))
            .cloned()
            .collect();
        let words: Vec<(String, Operand)> = (words.into_iter())
            .map(|(r, w)| (r, self.addr_of_place(w)))
            .collect();
        // Each exit the body takes past the `with`, numbered from 2 (0 is a normal end, 1 an
        // unwind).
        let mut exits: Vec<(ExitTargetKey, Ty, MirTy)> = Vec::new();
        let jumps = self.cx.with_jumps(body);
        if jumps && Exit::Return.taken_by(body) {
            let ret = (self.ret_exit.as_ref())
                .map(|rt| (rt.ty.clone(), rt.mty))
                .or_else(|| {
                    (self.with_exit_slots.iter())
                        .find(|s| s.key == ExitTargetKey::Return)
                        .map(|s| (s.ty.clone(), s.mty))
                });
            if let Some((ty, mty)) = ret {
                exits.push((ExitTargetKey::Return, ty, mty));
            }
        }
        let mut combined_outer_loops = self.outer_loops.clone();
        for lt in &self.loops {
            combined_outer_loops.push((lt.label.clone(), lt.ty.clone(), lt.mty));
        }
        let total_outer_loops = combined_outer_loops.len();
        for (lidx, (lbl, oty, omty)) in combined_outer_loops.iter().enumerate() {
            let lp = LoopRef {
                label: lbl.as_deref(),
                innermost: lidx + 1 == total_outer_loops,
            };
            if jumps && Exit::Break(lp).taken_by(body) {
                exits.push((ExitTargetKey::Break(lidx), oty.clone(), *omty));
            }
            if jumps && Exit::Continue(lp).taken_by(body) {
                exits.push((ExitTargetKey::Continue(lidx), Ty::Unit, MirTy::Unit));
            }
        }
        let mut exit_slots: Vec<WithExitSlot> = (exits.into_iter().zip(2..))
            .map(|((key, ty, mty), code)| WithExitSlot {
                key,
                code,
                ty,
                mty,
                param_local: None,
                caller_local: None,
            })
            .collect();
        // Each slot's address is passed after the clause's and the glue's `self`, where the body
        // takes its parameter (below).
        let mut slot_args = Vec::new();
        for slot in &mut exit_slots {
            if matches!(slot.key, ExitTargetKey::Return | ExitTargetKey::Break(_)) {
                let cloc = self.temp_local(slot.mty, Rvalue::ZeroInit(slot.mty));
                slot_args.push(self.addr_of_place(Place::local(cloc, slot.mty)));
                slot.caller_local = Some(cloc);
            }
        }

        let ret_mty = match with_ty {
            Some(t) => self.cx.mir_ty(t, span)?,
            None => MirTy::Unit,
        };
        // The body runs only where the installation's capability exists, so it is compiled
        // with that capability's features; one with more than its installer's is a call, never
        // inlined into code without them (LLVM's `areInlineCompatible`). A `Widest` arm's body
        // stays its installer's code: it is installed at a kernel's entry on every call, and a
        // body that is a call reads each local it names through memory.
        let features = self.features | self.cx.body_features(user_cid);
        let inline = if features == self.features {
            Inline::Always
        } else {
            Inline::Auto
        };
        let env = UnitEnv {
            features,
            inline,
            ..self.child_env()
        };
        let mut sub = FnBuilder::for_unit(self.cx, sym, ret_mty, FnShape::WithBody, env);
        let cap_lid = sub.add_param(MirTy::Ptr);
        for (n, vb) in vis.vars {
            let lid = sub.add_param(MirTy::Ptr);
            sub.bind_by_ref(n, vb, lid);
        }
        sub.inherited_caps = vis.caps.len() + 1;
        let mut caps = vis.caps;
        for (_, cb) in caps.iter_mut().filter(|(_, cb)| !cb.pruned) {
            cb.ptr = Operand::local(sub.add_param(MirTy::Ptr), MirTy::Ptr);
        }
        caps.reserve(1);
        sub.cap_scopes[0] = caps;
        let at = Operand::local(cap_lid, MirTy::Ptr);
        sub.bind_cap(cap_binder, user_cid.clone(), at, false);
        for (r, cid, _) in vis.frees {
            let lid = sub.add_param(MirTy::Ptr);
            sub.extra_free_caps
                .insert(r, (cid, Operand::local(lid, MirTy::Ptr)));
        }
        // Each pool at its own address, as a closure's environment holds it.
        for (r, _) in vis.pools {
            let lid = sub.add_param(MirTy::Ptr);
            (sub.pool_places).insert(r, Place::deref(lid, MirTy::Pool));
        }
        if let Some((orig_lid, sname, hdecl, ans)) = &self.clause_self {
            let lid = sub.add_param(MirTy::Ptr);
            call_args.push(Operand::local(*orig_lid, MirTy::Ptr));
            sub.enter_clause(lid, (*sname, *hdecl, *ans), self.drive_site.clone());
            sub.tail_drives = self.tail_drives.clone();
            sub.in_clause = self.in_clause;
            sub.in_shield = self.in_shield;
        }
        if let Some((orig_lid, sdecl, stargs, home)) = &self.drop_self {
            let lid = sub.add_param(MirTy::Ptr);
            call_args.push(Operand::local(*orig_lid, MirTy::Ptr));
            sub.enter_glue(lid, sdecl, stargs.clone(), home.clone());
        }
        for (r, at) in words {
            let lid = sub.add_param(MirTy::Ptr);
            call_args.push(at);
            sub.pool_envs.push((r, Place::deref(lid, MirTy::Ptr)));
        }
        call_args.extend(slot_args);
        for slot in &mut exit_slots {
            if slot.caller_local.is_some() {
                let plid = sub.add_param(MirTy::Ptr);
                slot.param_local = Some(plid);
            }
        }
        sub.outer_loops = combined_outer_loops;
        sub.with_exit_slots = exit_slots.clone();

        let Lowered {
            op: mut res,
            ty: bty,
            mut closure,
            ..
        } = sub.lower_block_typed(body, with_ty)?;
        // A body checked `!` never completes, whatever type its value lowers to: its caller
        // reads none.
        if with_ty == Some(&Ty::Never) {
            (res, closure) = (None, None);
        }
        // A literal the body made as its value has its environment in the body's frame, which
        // ends with the body: the body copies it into a slot of this function's, which the value
        // then names (decision 154: a `with` may yield a closure naming none of its own).
        let mut env_out = None;
        // Its pool words, which this function stores again where it moves a pool afterwards
        // (`relocate_pool`), as it does its own literals'.
        let mut env_words = Vec::new();
        if res.is_some()
            && let Some(c) = &closure
            && let Some(l) = c.env_local
        {
            env_words = (sub.pool_envs.iter())
                .filter(|(_, w)| w.local == l)
                .map(|(r, w)| (r.clone(), w.proj.clone(), w.ty))
                .collect();
            let env_mty = sub.locals[l.0 as usize];
            let out = sub.add_param(MirTy::Ptr);
            sub.assign(
                Place::deref(out, env_mty),
                Rvalue::Use(Operand::local(l, env_mty)),
            );
            let env = Operand::local(out, MirTy::Ptr);
            let func = c.func.clone();
            res = Some(sub.temp(
                MirTy::Struct(LayoutId::CLOSURE),
                Rvalue::Closure { func, env },
            ));
            env_out = Some(env_mty);
        }
        let used_slots = sub.with_exit_slots.clone();
        if let Some(op) = res {
            if bty != Ty::Never {
                sub.ret = sub.cx.mir_ty(&bty, span)?;
            }
            sub.emit_return_ok(op);
        } else {
            sub.emit_unreachable();
        }
        let fields = sub.body_fields();
        let mfn = sub.finish();
        self.cx.push_fn(mfn);
        let closure = match (closure, env_out) {
            (Some(c), Some(env_mty)) => {
                let slot = self.temp_local(env_mty, Rvalue::ZeroInit(env_mty));
                call_args.push(self.addr_of_place(Place::local(slot, env_mty)));
                for (r, proj, ty) in env_words {
                    let local = slot;
                    self.pool_envs.push((r, Place { local, proj, ty }));
                }
                Some(ClosureInfo {
                    env_local: Some(slot),
                    ..c
                })
            }
            (Some(c), None) => Some(self.closure_past_with(c, span)?),
            (None, _) => None,
        };
        for (f, does) in fields {
            match does {
                BodyField::Sets(moved) => self.set_field_flag(&f, moved),
                BodyField::ByAddress => call_args.push(self.field_flag_addr(&f)),
            }
        }
        Ok(WithBody {
            args: call_args,
            ty: bty,
            exits: used_slots,
            closure,
        })
    }

    /// Prunes from `caps`, those in scope at a `with` binding `new` over `body`, each capability
    /// the body cannot reach (`CapBinding::pruned`): one `hidden` behind a later one (or `new`)
    /// of its effect and region, which every lookup by effect or region (glue, canonical
    /// consumers, `Free`, reclaim) finds first, that the body does not name
    /// (`LowerCtx::with_names`, read only when some capability is so hidden). The first binding
    /// of the unit's frame capability, which `frame_srcs` reads, is kept. A nest of `n` `with`s
    /// of one effect whose bodies name only their own binders so passes each body one
    /// capability, not the `i` in scope at depth `i`. An inherited binding is hidden where it
    /// was, or behind one bound here since; so each binding is compared with those bound here,
    /// not with every later one.
    fn prune_caps(&mut self, caps: &mut [(Rc<str>, CapBinding)], new: &CapId, body: &'p Block) {
        let same = |a: &CapId, b: &CapId| a.effect() == b.effect() && a.region() == b.region();
        let inherited = self.inherited_caps.min(caps.len());
        let fresh: Vec<CapId> = (caps[inherited..].iter().map(|(_, cb)| cb.id.clone()))
            .chain([new.clone()])
            .collect();
        for (k, (_, cb)) in caps.iter_mut().enumerate() {
            // `fresh[j]` is `caps[inherited + j]`, and `new` last.
            let later = &fresh[(k + 1).saturating_sub(inherited)..];
            cb.hidden = (k < inherited && cb.hidden) || later.iter().any(|f| same(f, &cb.id));
        }
        let frame_at =
            (self.frame_cap.as_ref()).and_then(|f| caps.iter().position(|(_, cb)| cb.id == *f));
        let prunable = |k: usize, cb: &CapBinding| cb.hidden && !cb.pruned && frame_at != Some(k);
        if !caps.iter().enumerate().any(|(k, (_, cb))| prunable(k, cb)) {
            return;
        }
        let named = self.cx.with_names(body);
        for (k, (n, cb)) in caps.iter_mut().enumerate() {
            if prunable(k, cb) && !named.contains(&**n) {
                cb.pruned = true;
                cb.ptr = Operand::NullPtr;
            }
        }
    }

    pub(in crate::native::lower) fn build_finally_fn(
        &mut self,
        hdecl: &'p HandlerDecl,
        inst: &Inst,
        fb_block: &'p Block,
    ) -> Res<String> {
        // One function per instance, as for clauses: a `finally` may install its own handler.
        let key = UnitKey::Finally { inst: inst.clone() };
        if let Some(sym) = self.cx.instances.get(&key) {
            return Ok(sym.clone());
        }
        let sym = self.cx.fresh_sym(&format!(
            "finally.{}",
            mangle_inst(&hdecl.name, &inst.targs)
        ));
        self.cx.instances.insert(key, sym.clone());
        let frame_sname = self.cx.handler_frame(hdecl, &inst.targs, inst.ans)?;
        let env = UnitEnv {
            inline: Inline::Always,
            ty_subst: subst_for(&hdecl.tparams, &inst.targs),
            ..UnitEnv::default()
        };
        let mut sub =
            FnBuilder::for_unit(self.cx, sym.clone(), MirTy::Unit, FnShape::Fallible, env);
        let self_lid = sub.add_param(MirTy::Ptr);
        sub.enter_clause(self_lid, (frame_sname, hdecl, inst.ans), inst.site.clone());
        sub.bind_frame_caps(self_lid, frame_sname, hdecl, inst)?;
        if let Some(own_name) = &hdecl.finally_cap {
            let at = Operand::local(self_lid, MirTy::Ptr);
            sub.bind_cap(own_name, CapId::User(inst.clone()), at, false);
        }
        let ret_dst = sub.new_local(MirTy::Unit);
        let ret_bb = sub.new_block();
        sub.ret_exit = Some(RetTarget {
            dst: ret_dst,
            ty: Ty::Unit,
            mty: MirTy::Unit,
            exit_bb: ret_bb,
            reach: false,
            terminal: false,
        });
        let res = sub.lower_block(fb_block, Some(&Ty::Unit))?;
        let ret_reach = sub.ret_exit.as_ref().unwrap().reach;
        if res.is_some() && sub.cur.is_some() {
            sub.terminate(Terminator::Goto(ret_bb));
        }
        // A field `finally` moved out on some path is empty there, and releases nothing.
        let mut releases = Vec::new();
        for f in &hdecl.fields {
            let fty = sub.subst_ty(&f.ty);
            releases.extend(sub.state_release(self_lid, frame_sname, f, &fty)?);
        }
        // An unwind out of `finally` releases the state as its normal end does.
        for b in &mut sub.blocks {
            if let Terminator::Return { unw: Some(u), .. } = &b.term
                && !matches!(u, Operand::NullPtr)
            {
                b.stmts.extend(releases.iter().cloned());
            }
        }
        if res.is_none() && !ret_reach {
            sub.emit_unreachable();
            sub.cur = Some(ret_bb);
            sub.emit_unreachable();
            let mfn = sub.finish();
            self.cx.push_fn(mfn);
            return Ok(sym);
        }
        sub.cur = Some(ret_bb);
        for s in releases {
            sub.push_stmt(s);
        }
        sub.emit_return_ok(Operand::Unit);
        let mfn = sub.finish();
        self.cx.push_fn(mfn);
        Ok(sym)
    }
}

impl<'a, 'p> LowerCtx<'a, 'p> {
    /// The names `with` body `body` may resolve against a binding outside it: those it takes
    /// from outside it (`check::with_free_names`, memoised per `with` body).
    fn with_names(&mut self, body: &'p Block) -> Rc<HashSet<&'p str>> {
        crate::check::with_free_names(body, &mut self.with_names)
    }

    /// Whether `with` body `body` holds a `return`, `break` or `continue` anywhere (closures
    /// included): only then may it take an exit past its `with` (`Exit::taken_by`). Memoised
    /// per body, as `with_names`, so a nest of `n` `with`s is walked once, not once per level.
    fn with_jumps(&mut self, body: &'p Block) -> bool {
        if let Some(&j) = self.with_jumps.get(&std::ptr::from_ref(body)) {
            return j;
        }
        let j = self.jumps_under(Child::Block(body));
        self.with_jumps.insert(std::ptr::from_ref(body), j);
        j
    }

    /// Whether `node` or a child of it is a `return`, `break` or `continue` (`with_jumps`).
    fn jumps_under(&mut self, node: Child<'p>) -> bool {
        let with = match node {
            Child::Expr(e) => match &e.kind {
                ExprKind::Return(_) | ExprKind::Break(..) | ExprKind::Continue(_) => return true,
                ExprKind::With { body, .. } => Some(body as *const Block),
                _ => None,
            },
            Child::Block(_) => None,
        };
        let found = node.try_children(&mut |c| {
            let jumps = match c {
                Child::Block(b) if with.is_some_and(|w| std::ptr::eq(b, w)) => self.with_jumps(b),
                c => self.jumps_under(c),
            };
            if jumps {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        });
        found.is_break()
    }
}
