//! Suspending handlers (design §8, §10.2; core.md §1.3): a suspending op saves its arguments in
//! the handler's `with` frame and suspends every step function up to the `with`, whose drive
//! loop runs the clause; `resume` steps the body again, a tail `resume` by returning to that loop.

use super::*;
use crate::syntax::ExprId;

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    /// An unwind of `hdecl`'s clauses caught at its `with` (instance `inst`, frame `frame` behind
    /// `h`): a `raise` runs its clause on the arguments the perform saved in the frame,
    /// answering `ans` into `dst` and its unwind into `unw`; an `abort(v)` left the answer in
    /// the frame when it has one (`has_ans`). Where both, or two `raise`s, can arrive, the
    /// frame's `HField::Raised` says which (`tags_unwinds`).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn emit_raise_catch(
        &mut self,
        hdecl: &'p HandlerDecl,
        inst: &Inst,
        frame: LayoutId,
        h: LocalId,
        ans: (&Ty, &MirTy),
        has_ans: bool,
        dst: LocalId,
        unw: LocalId,
    ) -> Res<()> {
        let mut raises = hdecl.clauses.iter().filter(|c| c.kind == Kind::Raise);
        if !tags_unwinds(hdecl) {
            return match raises.next() {
                Some(cl) => self.emit_raise_clause(hdecl, inst, frame, h, cl, ans, dst, unw),
                None => self.emit_abort_answer(frame, h, ans.1, has_ans, dst),
            };
        }
        let tag_p = self.frame_field_place(h, frame, HField::Raised)?;
        let tag = self.temp_local(MirTy::Int, Rvalue::Use(Operand::Place(tag_p)));
        let mut arms = Vec::new();
        for cl in raises {
            arms.push((self.op_number(hdecl, &cl.op)?, cl, self.new_block()));
        }
        let (aborted, join) = (self.new_block(), self.new_block());
        self.terminate(Terminator::Switch {
            discr: Operand::local(tag, MirTy::Int),
            targets: arms.iter().map(|(v, _, b)| (*v, *b)).collect(),
            otherwise: aborted,
        });
        for (_, cl, bb) in arms {
            self.cur = Some(bb);
            self.emit_raise_clause(hdecl, inst, frame, h, cl, ans, dst, unw)?;
            self.terminate(Terminator::Goto(join));
        }
        self.cur = Some(aborted);
        self.emit_abort_answer(frame, h, ans.1, has_ans, dst)?;
        self.terminate(Terminator::Goto(join));
        self.cur = Some(join);
        Ok(())
    }

    /// `raise` clause `cl` of `emit_raise_catch`, run on the arguments its perform saved.
    #[allow(clippy::too_many_arguments)]
    fn emit_raise_clause(
        &mut self,
        hdecl: &'p HandlerDecl,
        inst: &Inst,
        frame: LayoutId,
        h: LocalId,
        cl: &'p Clause,
        (ans_ty, ans_mty): (&Ty, &MirTy),
        dst: LocalId,
        unw: LocalId,
    ) -> Res<()> {
        let mut r_args = vec![Operand::local(h, MirTy::Ptr)];
        for i in 0..cl.params.len() {
            let p = self.frame_field_place(h, frame, HField::Raise(&cl.op, i))?;
            r_args.push(Operand::Place(p));
        }
        let cl_sym = (self.cx).instantiate_clause(hdecl, inst, cl, ans_ty, cl.span)?;
        let cl_unw = self.new_local(MirTy::Ptr);
        self.push_stmt(MirStmt::Call {
            dst: Place::local(dst, *ans_mty),
            callee: Callee::Fn(cl_sym),
            ret: RetShape::Fallible { unw: cl_unw },
            args: r_args,
        });
        self.assign(
            Place::local(unw, MirTy::Ptr),
            Rvalue::Use(Operand::local(cl_unw, MirTy::Ptr)),
        );
        Ok(())
    }

    /// The answer an `abort(v)` left in frame `frame` behind `h`, when the `with` has one.
    fn emit_abort_answer(
        &mut self,
        frame: LayoutId,
        h: LocalId,
        ans_mty: &MirTy,
        has_ans: bool,
        dst: LocalId,
    ) -> Res<()> {
        if has_ans {
            let ans = self.frame_field_place(h, frame, HField::Ans)?;
            self.assign(
                Place::local(dst, *ans_mty),
                Rvalue::Use(Operand::Place(ans)),
            );
        }
        Ok(())
    }

    /// Op `op` of `hdecl`'s effect numbered as `HField::Req` and `HField::Raised` number it:
    /// its index plus one.
    pub(super) fn op_number(&self, hdecl: &HandlerDecl, op: &str) -> Res<i64> {
        let effect = (self.cx.idx.effect_decl(&hdecl.effect))
            .ok_or_else(|| format!("unknown effect `{}`", hdecl.effect))?;
        let (idx, _) = (self.cx.op_of(effect, op)).ok_or_else(|| format!("unknown op `{op}`"))?;
        Ok(idx as i64 + 1)
    }

    /// Steps the body of `d`'s `with` (frame `frame`, with frame `h`) until it returns or a
    /// clause answers: each suspension on `h` runs its clause, whose tail `resume` loops; any
    /// other suspension suspends this function. `at` is the `resume` or `cancel` that drives,
    /// none for the `with`: with one, `frame` may be a continuation of a task-making handler (a
    /// task's frame steps through its header and is freed once done, `emit_cont_dispatch`), and
    /// the steps and the clauses run between them are shielded if a `shield` encloses it
    /// (`LowerCtx::shielded_drives`, `HandlerInst::in_shield`). With `nests` (a clause's drive
    /// outside its tail position), each clause run takes a frame chunk of the handler's first
    /// Δ_inst `Alloc` (R-FrameAlloc clauses 6 and 8).
    pub(super) fn emit_drive(
        &mut self,
        d: &DriveCtx<'p>,
        h: LocalId,
        frame: Operand,
        (cancel_first, nests): (bool, bool),
        at: Option<ExprId>,
    ) -> Res<DriveOut> {
        self.emit_drive_from(
            d,
            h,
            frame,
            Operand::Bool(cancel_first),
            (cancel_first, nests),
            at,
        )
    }

    /// `emit_drive` whose first step's cancel flag is `first`; `cancel_first` says whether it
    /// is statically a `cancel` (R-FrameAlloc clause 8's halt reads it).
    pub(super) fn emit_drive_from(
        &mut self,
        d: &DriveCtx<'p>,
        h: LocalId,
        frame: Operand,
        first: Operand,
        (cancel_first, nests): (bool, bool),
        at: Option<ExprId>,
    ) -> Res<DriveOut> {
        let shields = at.is_some_and(|e| self.in_shield || self.cx.shielded_drives.contains(&e));
        let inst = match shields {
            true => self.cx.in_shield(&d.inst),
            false => d.inst.clone(),
        };
        let dst = self.new_local(d.ans_mty);
        let code = self.new_local(MirTy::Int);
        let unw = self.new_local(MirTy::Ptr);
        let susp = self.new_local(MirTy::Bool);
        let flag = self.temp_local(MirTy::Bool, Rvalue::Use(first));
        let executor = crate::prelude::cancelling_executor(d.hdecl);
        let halt = if executor && d.hdecl.clauses.iter().any(|c| c.kind == Kind::Once) {
            let l = self.temp_local(MirTy::Bool, Rvalue::Use(Operand::Bool(false)));
            Some(l)
        } else {
            None
        };
        let plain = !(at.is_some() && d.tasks);
        // The frame the body's last suspension started at and its direct step: a resume
        // continues there, not by stepping every frame down to it (`mir::Direct`).
        let null = || Rvalue::Use(Operand::NullPtr);
        let inner = plain.then(|| {
            (
                self.temp_local(MirTy::Ptr, null()),
                self.temp_local(MirTy::Ptr, null()),
            )
        });
        let was = self.running_was(d, h, &frame, None)?;
        let loop_bb = self.new_block();
        self.terminate(Terminator::Goto(loop_bb));
        self.cur = Some(loop_bb);
        if !self.cx.shielded_drives.is_empty() {
            let by = Operand::Int(shields.into());
            let n = self.rt_value(MirTy::Int, RtFn::ShieldDepth, vec![by]);
            let p = self.frame_field_place(h, d.frame, HField::Depth)?;
            self.assign(p, Rvalue::Use(n));
        }
        let step = |via: Option<Operand>| MirStmt::StepCall {
            susp,
            dst: Place::local(dst, d.ans_mty),
            code: Some(code),
            unw,
            func: d.body_fn.clone(),
            frame: frame.clone(),
            cancel: Operand::local(flag, MirTy::Bool),
            via,
        };
        let s_bb = self.new_block();
        let task = if let Some((inner, istep)) = inner {
            // Only the body steps here (`set_running`).
            if let Some(was) = was {
                self.set_running(d, h, Operand::local(was, MirTy::Ptr))?;
            }
            let walk = self.new_block();
            let below = self.new_block();
            let jump = self.new_block();
            let ptr = |l| Operand::local(l, MirTy::Ptr);
            let none = Rvalue::Binary(BinOp::Eq, ptr(inner), Operand::NullPtr);
            let none = self.temp_local(MirTy::Bool, none);
            self.branch(Operand::local(none, MirTy::Bool), walk, below);
            self.cur = Some(below);
            let top = Rvalue::Binary(BinOp::Eq, ptr(inner), frame.clone());
            let top = self.temp_local(MirTy::Bool, top);
            self.branch(Operand::local(top, MirTy::Bool), walk, jump);
            self.cur = Some(jump);
            self.push_stmt(MirStmt::IrCall {
                dst: Some(Place::local(susp, MirTy::Bool)),
                func: IrFn::Direct,
                args: vec![ptr(istep), ptr(inner), Operand::local(flag, MirTy::Bool)],
            });
            self.branch(Operand::local(susp, MirTy::Bool), s_bb, walk);
            self.cur = Some(walk);
            self.push_stmt(step(None));
            None
        } else {
            Some(self.emit_cont_dispatch(d, h, &frame, &step, was)?)
        };
        let out_bb = self.new_block();
        let done_bb = self.new_block();
        self.branch(Operand::local(susp, MirTy::Bool), s_bb, done_bb);
        self.cur = Some(done_bb);
        if shields {
            self.rt_value(MirTy::Int, RtFn::ShieldDepth, vec![Operand::Int(-1)]);
        }
        if let Some((tf, is_body)) = task {
            self.emit_task_end(d, h, tf, is_body, unw)?;
        }
        self.terminate(Terminator::Goto(out_bb));
        self.cur = Some(s_bb);
        if shields {
            self.rt_value(MirTy::Int, RtFn::ShieldDepth, vec![Operand::Int(-1)]);
        }
        if inner.is_some() {
            self.set_running(d, h, Operand::NullPtr)?;
        }
        if let Some((inner, istep)) = inner {
            for (l, step) in [(inner, false), (istep, true)] {
                let body = d.body_fn.clone();
                self.assign(Place::local(l, MirTy::Ptr), Rvalue::Noted { step, body });
            }
        }
        let req = self.new_local(MirTy::Int);
        let req_p = self.frame_field_place(h, d.frame, HField::Req)?;
        self.assign(
            Place::local(req, MirTy::Int),
            Rvalue::Use(Operand::Place(req_p.clone())),
        );
        let mine_bb = self.new_block();
        let outer_bb = self.new_block();
        self.branch(Operand::local(req, MirTy::Int), mine_bb, outer_bb);
        self.cur = Some(outer_bb);
        if self.drive_outward(d) {
            let re = self.new_block();
            if let Some(was) = was {
                self.set_running(d, h, Operand::local(was, MirTy::Ptr))?;
            }
            let at = self.at;
            self.note_cost(|| crate::native::cost::Note::Suspends {
                what: "a `with` passing on a suspension of its body to a handler outside it".into(),
                at,
            });
            self.terminate(Terminator::Suspend { resume: re });
            self.cur = Some(re);
            self.running_was(d, h, &frame, was)?;
            let c = self.cancel_flag();
            self.assign(
                Place::local(flag, MirTy::Bool),
                Rvalue::Use(Operand::local(c, MirTy::Bool)),
            );
            self.terminate(Terminator::Goto(loop_bb));
        } else {
            self.terminate(Terminator::Unreachable);
        }

        self.cur = Some(mine_bb);
        self.assign(req_p, Rvalue::Use(Operand::Int(0)));
        let effect = (self.cx.idx.effect_decl(&d.hdecl.effect))
            .ok_or_else(|| format!("unknown effect `{}`", d.hdecl.effect))?;
        let mut arms = Vec::new();
        for (i, op) in effect.ops.iter().enumerate() {
            let suspends = |c: &&Clause| self.cx.kinds.kind(c).suspends();
            if let Some(cl) = (self.cx.clause_of(d.hdecl, &op.name)).filter(suspends) {
                arms.push((i as i64 + 1, cl, self.new_block()));
            }
        }
        let bad = self.new_block();
        self.terminate(Terminator::Switch {
            discr: Operand::local(req, MirTy::Int),
            targets: arms.iter().map(|(v, _, b)| (*v, *b)).collect(),
            otherwise: bad,
        });
        self.cur = Some(bad);
        self.terminate(Terminator::Unreachable);
        for (_, cl, bb) in arms {
            self.cur = Some(bb);
            if let Some(halt) = halt
                && cl.kind == Kind::Once
            {
                let sh = self.frame_field_place(h, d.frame, HField::Shield)?;
                let run = self.new_block();
                let coin_bb = self.new_block();
                self.branch(Operand::Place(sh), run, coin_bb);
                self.cur = Some(coin_bb);
                let c = self.rt_value(MirTy::Bool, RtFn::Coin, Vec::new());
                let xc = self.new_block();
                self.branch(c, xc, run);
                self.cur = Some(xc);
                self.assign(
                    Place::local(halt, MirTy::Bool),
                    Rvalue::Use(Operand::Bool(true)),
                );
                self.assign(
                    Place::local(flag, MirTy::Bool),
                    Rvalue::Use(Operand::Bool(true)),
                );
                self.terminate(Terminator::Goto(loop_bb));
                self.cur = Some(run);
            }
            // A perform inside a `shield` is answered by the clause as covered by it.
            let covered = self.cx.covered(&inst);
            let runs = if covered == inst {
                vec![(inst.clone(), self.cur)]
            } else {
                let sh = self.frame_field_place(h, d.frame, HField::Shield)?;
                let (under, open) = (self.new_block(), self.new_block());
                self.branch(Operand::Place(sh), under, open);
                vec![(covered, Some(under)), (inst.clone(), Some(open))]
            };
            for (inst, bb) in runs {
                self.cur = bb;
                let sym = (self.cx).instantiate_clause(d.hdecl, &inst, cl, &d.ans_ty, cl.span)?;
                // Under a non-tail `cancel`, a clause of a handler with no `Alloc` in Δ_inst never
                // runs again: R-FrameAlloc clause 8 rejects a `with` whose cleanup could re-enter it.
                if cancel_first && self.in_clause && !self.cx.frame_srcs.contains_key(&sym) {
                    self.terminate(Terminator::Halt(Operand::Str(
                        "a clause re-entered under its own `cancel` with no `Alloc` (R-FrameAlloc clause 8)"
                            .into(),
                    )));
                    continue;
                }
                let mut args = vec![Operand::local(h, MirTy::Ptr)];
                for j in 0..cl.params.len() {
                    let p = self.frame_field_place(h, d.frame, HField::Raise(&cl.op, j))?;
                    args.push(Operand::Place(p));
                }
                args.push(frame.clone());
                // A clause run above the one driving here takes its frame chunk at every run, as
                // the interpreter does (`M::nested_clause_cap`): the clause's frame where the frame
                // pass finds the call recursive, given back after the run either way.
                let chunk = match self.cx.frame_srcs.get(&sym).cloned() {
                    Some(FrameSrc::Chunk { path, backing, .. }) if nests => {
                        let env = self.chunk_env(&Operand::local(h, MirTy::Ptr), &path);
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
                let ty = d.ans_mty;
                let (cl_val, cl_unw) = self.call_fallible(ty, Callee::Fn(sym), args);
                if let Some((backing, env, fp)) = chunk {
                    let layout = crate::native::passes::frame::chunk_layout();
                    let args = [backing, env, fp].into_iter().chain(layout);
                    self.rt(None, RtFn::FrameChunkFree, args.collect());
                }
                let tail_p = self.frame_field_place(h, d.frame, HField::Tail)?;
                let tail_bb = self.new_block();
                let ret_bb = self.new_block();
                self.branch(Operand::Place(tail_p.clone()), tail_bb, ret_bb);
                self.cur = Some(tail_bb);
                self.assign(tail_p, Rvalue::Use(Operand::Bool(false)));
                // A tail `cancel` steps the body once more, unwinding it (R-FrameAlloc clause 7).
                let tc_p = self.frame_field_place(h, d.frame, HField::TCancel)?;
                self.assign(
                    Place::local(flag, MirTy::Bool),
                    Rvalue::Use(Operand::Place(tc_p.clone())),
                );
                self.assign(tc_p, Rvalue::Use(Operand::Bool(false)));
                self.terminate(Terminator::Goto(loop_bb));
                self.cur = Some(ret_bb);
                self.assign(
                    Place::local(dst, d.ans_mty),
                    Rvalue::Use(Operand::local(cl_val, d.ans_mty)),
                );
                self.assign(Place::local(code, MirTy::Int), Rvalue::Use(Operand::Int(0)));
                self.assign(
                    Place::local(unw, MirTy::Ptr),
                    Rvalue::Use(Operand::local(cl_unw, MirTy::Ptr)),
                );
                self.terminate(Terminator::Goto(out_bb));
            }
        }
        self.cur = Some(out_bb);
        if let Some(was) = was {
            self.set_running(d, h, Operand::local(was, MirTy::Ptr))?;
        }
        Ok(DriveOut {
            inst,
            dst,
            code,
            unw,
            halt,
        })
    }

    /// An unwind of the driven body aimed at `h` ends there: a cancel answers `()`, a `raise`
    /// runs its clause, a `fallible` abort answers its value. Then an executor's cancel halts.
    /// An exit carried as that unwind passes a `resume` site and is the exit again at the
    /// `with` (`at_with`).
    pub(super) fn emit_drive_catch(
        &mut self,
        d: &DriveCtx<'p>,
        h: LocalId,
        out: &DriveOut,
        at_with: bool,
    ) -> Res<()> {
        let caught = self.new_block();
        let after = self.new_block();
        let is_mine = self.temp_local(
            MirTy::Bool,
            Rvalue::Binary(
                BinOp::Eq,
                Operand::local(out.unw, MirTy::Ptr),
                Operand::local(h, MirTy::Ptr),
            ),
        );
        self.branch_cold(Operand::local(is_mine, MirTy::Bool), caught, after);
        self.cur = Some(caught);
        if d.exits {
            let ex = self.frame_field_place(h, d.frame, HField::Exit)?;
            let none = self.temp_local(
                MirTy::Bool,
                Rvalue::Binary(BinOp::Eq, Operand::Place(ex.clone()), Operand::Int(0)),
            );
            let exit_bb = self.new_block();
            let abort_bb = self.new_block();
            self.branch(Operand::local(none, MirTy::Bool), abort_bb, exit_bb);
            self.cur = Some(exit_bb);
            if at_with {
                self.assign(
                    Place::local(out.code, MirTy::Int),
                    Rvalue::Use(Operand::Place(ex.clone())),
                );
                self.assign(ex, Rvalue::Use(Operand::Int(0)));
                self.assign(
                    Place::local(out.unw, MirTy::Ptr),
                    Rvalue::Use(Operand::NullPtr),
                );
            }
            self.terminate(Terminator::Goto(after));
            self.cur = Some(abort_bb);
        }
        self.assign(
            Place::local(out.unw, MirTy::Ptr),
            Rvalue::Use(Operand::NullPtr),
        );
        let cancel_p = self.frame_field_place(h, d.frame, HField::Cancel)?;
        let cancelled = self.new_block();
        let raised = self.new_block();
        self.branch(Operand::Place(cancel_p.clone()), cancelled, raised);
        self.cur = Some(cancelled);
        self.assign(cancel_p, Rvalue::Use(Operand::Bool(false)));
        self.assign(
            Place::local(out.dst, d.ans_mty),
            Rvalue::ZeroInit(d.ans_mty),
        );
        self.terminate(Terminator::Goto(after));
        self.cur = Some(raised);
        let has_ans = d.inst.ans.is_some();
        let ans = (&d.ans_ty, &d.ans_mty);
        self.emit_raise_catch(
            d.hdecl, &out.inst, d.frame, h, ans, has_ans, out.dst, out.unw,
        )?;
        self.terminate(Terminator::Goto(after));
        self.cur = Some(after);
        if let Some(halt) = out.halt {
            let halt_bb = self.new_block();
            let go = self.new_block();
            self.branch_cold(Operand::local(halt, MirTy::Bool), halt_bb, go);
            self.cur = Some(halt_bb);
            self.terminate(Terminator::Halt(Operand::Str(
                "the executor cancelled the task".into(),
            )));
            self.cur = Some(go);
        }
        Ok(())
    }

    /// A suspending op: its arguments and number go to the handler's frame, this function
    /// suspends, and its next step reads the resumed value or unwinds the cancel to `with`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_suspending_perform(
        &mut self,
        hdecl: &'p HandlerDecl,
        inst: &Inst,
        cl: &'p Clause,
        op_ret: &Ty,
        frame_ptr: Operand,
        arg_ops: Vec<Operand>,
        shielded: bool,
        span: Span,
    ) -> Res<Option<Operand>> {
        let frame = self.cx.handler_frame(hdecl, &inst.targs, inst.ans)?;
        // `h` lives in the frame for the resume; the stores before the suspension go through
        // `hs`, dead there, which LLVM keeps in a register: through `h` each one reloaded it,
        // since a store through it may alias the frame for LLVM.
        let hs = self.temp_local(MirTy::Ptr, Rvalue::Use(frame_ptr));
        let h = self.temp_local(MirTy::Ptr, Rvalue::Use(Operand::local(hs, MirTy::Ptr)));
        for (i, op) in arg_ops.into_iter().enumerate() {
            let p = self.frame_field_place(hs, frame, HField::Raise(&cl.op, i))?;
            self.assign(p, Rvalue::Use(op));
        }
        let n = self.op_number(hdecl, &cl.op)?;
        let req = self.frame_field_place(hs, frame, HField::Req)?;
        self.assign(req, Rvalue::Use(Operand::Int(n)));
        let sh = self.frame_field_place(hs, frame, HField::Shield)?;
        // A handler between here and `with` may drive this body inside a `shield` of its clause.
        let driven = if shielded || self.cx.shielded_drives.is_empty() {
            self.assign(sh, Rvalue::Use(Operand::Bool(shielded)));
            None
        } else {
            let base = self.frame_field_place(hs, frame, HField::Depth)?;
            let n = self.rt_value(MirTy::Int, RtFn::ShieldDepth, vec![Operand::Int(0)]);
            let more = Rvalue::Binary(BinOp::Lt, Operand::Place(base), n);
            let more = Operand::local(self.temp_local(MirTy::Bool, more), MirTy::Bool);
            self.assign(sh, Rvalue::Use(more.clone()));
            Some(more)
        };
        let sources = self.cx.sources;
        self.note_cost(|| crate::native::cost::Note::Suspends {
            what: format!(
                "perform `{}.{}`, a `{}` clause of `{}`",
                sources.surface_name(&hdecl.effect).unwrap_or(&hdecl.effect),
                cl.op,
                cl.kind,
                sources.surface_name(&hdecl.name).unwrap_or(&hdecl.name)
            ),
            at: span,
        });
        self.note_perform(inst, &cl.op, || {
            let effect = sources.surface_name(&hdecl.effect).unwrap_or(&hdecl.effect);
            format!("{effect}.{}", cl.op)
        });
        let resume = self.new_block();
        self.terminate(Terminator::Suspend { resume });
        self.cur = Some(resume);
        let c = Operand::local(self.cancel_flag(), MirTy::Bool);
        if shielded || driven.is_some() {
            // Only this site knows whether its continuation may be cancelled: the frame of the
            // `with` is shared by every task it runs.
            let halt_bb = self.new_block();
            let go = self.new_block();
            match driven {
                None => self.branch_cold(c.clone(), halt_bb, go),
                Some(driven) => {
                    let cancelled = self.new_block();
                    self.branch_cold(c.clone(), cancelled, go);
                    self.cur = Some(cancelled);
                    self.branch(driven, halt_bb, go);
                }
            }
            self.cur = Some(halt_bb);
            self.terminate(Terminator::Halt(Operand::Str(
                "cancel of a suspension inside `shield`".into(),
            )));
            self.cur = Some(go);
        }
        if !shielded {
            self.unwind_if_cancelled(c, h, frame, |_| {})?;
        }
        if *op_ret == Ty::Never {
            self.emit_unreachable();
            return Ok(None);
        }
        let rm = self.cx.mir_ty(op_ret, span)?;
        let dst = self.new_local(rm);
        if submits_device_op(cl) {
            // A device op's completion waits in the runtime: the drive of the continuation
            // holding it hands it to this resume (`drive_held`), or the clause's own `resume`
            // does (`weir_rt_slot_hand`). A cancelled op has none: its continuation is
            // cancelled, so unwind as a cancel.
            let is_cancel = self.rt_value(MirTy::Bool, RtFn::SlotCancelled, Vec::new());
            if *op_ret == Ty::Unit {
                // `op_timeout`'s completion is no value, and the continuation may also come back
                // from a plain `resume` or a `slot_park`, which hand nothing over.
                self.unwind_if_cancelled(is_cancel, h, frame, |_| {})?;
                return Ok(Some(Operand::Unit));
            }
            if rm == MirTy::Bool {
                // A `Bool` completion (`op_park_timeout`'s) is one truth, not a `Result`'s two
                // words: the runtime answers it as an `i8`.
                self.unwind_if_cancelled(is_cancel, h, frame, |fb| {
                    let b = fb.rt_value(MirTy::Bool, RtFn::SlotCompletionBool, Vec::new());
                    fb.assign(Place::local(dst, rm), Rvalue::Use(b));
                })?;
                return Ok(Some(Operand::local(dst, rm)));
            }
            let addr = self.addr_of_place(Place::local(dst, rm));
            self.unwind_if_cancelled(is_cancel, h, frame, |fb| {
                fb.rt(None, RtFn::SlotCompletion, vec![addr]);
            })?;
            return Ok(Some(Operand::local(dst, rm)));
        }
        let rp = self.frame_field_place(h, frame, HField::Res(rm))?;
        self.assign(Place::local(dst, rm), Rvalue::Use(Operand::Place(rp)));
        Ok(Some(Operand::local(dst, rm)))
    }

    /// Branches on `cancelled`: when it holds, the perform unwinds as a cancel aimed at its
    /// `with` (frame layout `frame` behind `h`), else `value` runs; the unwind is then
    /// checked.
    fn unwind_if_cancelled(
        &mut self,
        cancelled: Operand,
        h: LocalId,
        frame: LayoutId,
        value: impl FnOnce(&mut Self),
    ) -> Res<()> {
        let u = self.new_local(MirTy::Ptr);
        let cancel_bb = self.new_block();
        let value_bb = self.new_block();
        let join = self.new_block();
        self.branch_cold(cancelled, cancel_bb, value_bb);
        self.cur = Some(cancel_bb);
        let cp = self.frame_field_place(h, frame, HField::Cancel)?;
        self.assign(cp, Rvalue::Use(Operand::Bool(true)));
        self.assign(
            Place::local(u, MirTy::Ptr),
            Rvalue::Use(Operand::local(h, MirTy::Ptr)),
        );
        self.terminate(Terminator::Goto(join));
        self.cur = Some(value_bb);
        value(self);
        self.assign(Place::local(u, MirTy::Ptr), Rvalue::Use(Operand::NullPtr));
        self.terminate(Terminator::Goto(join));
        self.cur = Some(join);
        self.check_unw(u)
    }

    /// A `resume`/`cancel` in a clause or `finally` of a handler with no suspending clause and
    /// no `Slots` field never runs: every continuation its state owns was captured at one of
    /// its suspensions or made by `task` (R-ContCapture clauses 2, 3), so it holds none, and
    /// a `pop` of its always-empty queues halts first. Ends the path with that halt.
    fn undriven_drive(&mut self, what: &str) -> bool {
        let undriven = self.drive_site.is_none()
            && (self.clause_self.as_ref()).is_some_and(|c| !self.cx.handler_drives(c.2));
        if undriven {
            self.terminate(Terminator::Halt(Operand::Str(format!(
                "`{what}` of a continuation a non-suspending handler holds"
            ))));
        }
        undriven
    }

    /// The installation a `resume`/`cancel` here belongs to, and its `with` frame pointer.
    pub(super) fn drive_here(&self, what: &str, span: Span) -> Res<(DriveCtx<'p>, LocalId)> {
        let site = (self.drive_site.as_ref())
            .ok_or_else(|| Outside::at(format!("`{what}` outside its handler's clauses"), span))?;
        let d = (self.cx.drives.get(site).cloned()).ok_or_else(|| {
            Outside::at(
                format!("`{what}` before its handler's answer type is known"),
                span,
            )
        })?;
        self.cx.drive_reads.borrow_mut().insert(site.clone());
        let h = (self.clause_self.as_ref().map(|c| c.0))
            .ok_or_else(|| Outside::at(format!("`{what}` outside a clause"), span))?;
        Ok((d, h))
    }

    fn cont_operand(&mut self, k: &str, span: Span) -> Res<(Operand, Ty)> {
        let vb = (self.lookup_var(k).cloned())
            .ok_or_else(|| Outside::at(format!("unknown continuation `{k}`"), span))?;
        let Ty::Cont(t, _) = &vb.ty else {
            return Err(Outside::at(format!("`{k}` is not a continuation"), span));
        };
        let t = self.subst_ty(t);
        let p = self.var_place(&vb)?;
        Ok((Operand::Place(p), t))
    }

    /// What a `resume` of `k` needs before its value is lowered: the installation, its `with`
    /// frame pointer, the continuation and the type it takes, checked in this order; `None`
    /// when the drive is undriven, which ends the path.
    pub(super) fn resume_cont(&mut self, k: &str, span: Span) -> Res<Option<ResumeCont<'p>>> {
        if self.undriven_drive("resume") {
            return Ok(None);
        }
        let (drive, with_frame) = self.drive_here("resume", span)?;
        let (k, ty) = self.cont_operand(k, span)?;
        Ok(Some(ResumeCont {
            drive,
            with_frame,
            k,
            ty,
        }))
    }

    /// `resume k(v)` (expression `id`) once `v` is lowered to `vop` at `cont.ty`
    /// (`resume_cont`); `None` when control does not get past `v`.
    pub(super) fn lower_resume(
        &mut self,
        id: ExprId,
        k: &str,
        cont: ResumeCont<'p>,
        vop: Option<Operand>,
        span: Span,
    ) -> Res<(Option<Operand>, Ty)> {
        let ResumeCont {
            drive: d,
            with_frame: h,
            k: kop,
            ty: t,
        } = cont;
        let Some(vop) = vop else {
            return Ok((None, d.ans_ty.clone()));
        };
        let tm = self.cx.mir_ty(&t, span)?;
        self.drive_held(&d, &kop, false);
        if self.hand_cont.as_deref() == Some(k) {
            // The perform site reads the runtime's hand, as after a device completion.
            if tm == MirTy::Bool {
                self.rt(None, RtFn::SlotHandBool, vec![vop]);
            } else {
                let v = self.temp_local(tm, Rvalue::Use(vop));
                let addr = self.addr_of_place(Place::local(v, tm));
                self.rt(None, RtFn::SlotHand, vec![addr]);
            }
        } else {
            let rp = self.frame_field_place(h, d.frame, HField::Res(tm))?;
            self.assign(rp, Rvalue::Use(vop));
        }
        if self.tail_drives.contains(&id) {
            let tp = self.frame_field_place(h, d.frame, HField::Tail)?;
            self.assign(tp, Rvalue::Use(Operand::Bool(true)));
            let z = self.temp_local(d.ans_mty, Rvalue::ZeroInit(d.ans_mty));
            return Ok((Some(Operand::local(z, d.ans_mty)), d.ans_ty.clone()));
        }
        self.uncover(k);
        let out = self.emit_drive(&d, h, kop, (false, self.in_clause), Some(id))?;
        if d.exits {
            self.exit_as_unwind(&d, h, &out)?;
        }
        self.emit_drive_catch(&d, h, &out, false)?;
        self.check_unw(out.unw)?;
        Ok((Some(Operand::local(out.dst, d.ans_mty)), d.ans_ty.clone()))
    }

    /// Before a `resume` or `cancel` of `k` by a handler holding a table: when `k` holds its
    /// op's completion (its header `slot` negative, rt.c `held_put`, which `slot_take` made), the
    /// runtime hands the completion to `k`'s perform site, or halts a cancel (R-Device clause 7),
    /// as the interpreter's `K::Complete` does, however long `k` was parked or queued since.
    fn drive_held(&mut self, d: &DriveCtx<'p>, k: &Operand, cancel: bool) {
        if !d.tasks {
            return;
        }
        let kl = self.temp_local(MirTy::Ptr, Rvalue::Use(k.clone()));
        let i32t = MirTy::Fixed(IntTy::I32);
        let hdr = mir::HDR_SLOT;
        let slot = Place::field_of_ptr(kl, LayoutId::FRAME_HEADER, hdr, i32t);
        let zero = Operand::Fixed(IntTy::I32, 0);
        let holds = self.temp(
            MirTy::Bool,
            Rvalue::Binary(BinOp::Lt, Operand::Place(slot), zero),
        );
        let call = self.new_block();
        let join = self.new_block();
        self.branch_cold(holds, call, join);
        self.cur = Some(call);
        let args = vec![Operand::local(kl, MirTy::Ptr), Operand::Bool(cancel)];
        self.rt(None, RtFn::SlotDrive, args);
        self.terminate(Terminator::Goto(join));
        self.cur = Some(join);
    }

    pub(super) fn lower_cancel(
        &mut self,
        e: &'p Expr,
        k: &str,
        span: Span,
    ) -> Res<(Option<Operand>, Ty)> {
        if self.undriven_drive("cancel") {
            return Ok((None, Ty::Never));
        }
        let (d, h) = self.drive_here("cancel", span)?;
        let (kop, _) = self.cont_operand(k, span)?;
        self.drive_held(&d, &kop, true);
        // In tail position the clause needs no frame past the `cancel`: its delimiter's drive
        // unwinds the body (R-FrameAlloc clause 7), as a tail `resume` resumes it.
        if self.tail_drives.contains(&e.id) {
            for f in [HField::Tail, HField::TCancel] {
                let p = self.frame_field_place(h, d.frame, f)?;
                self.assign(p, Rvalue::Use(Operand::Bool(true)));
            }
            return Ok((Some(Operand::Unit), Ty::Unit));
        }
        self.uncover(k);
        let out = self.emit_drive(&d, h, kop, (true, self.in_clause), Some(e.id))?;
        self.emit_drive_catch(&d, h, &out, false)?;
        self.check_unw(out.unw)?;
        Ok((Some(Operand::Unit), Ty::Unit))
    }

    /// The resumed body left past its `with` (exit code ≥ 2): to this clause or `finally` that
    /// is an unwind aimed at the `with`, running their guards and crossed `finally`s on the way
    /// (W-Exit clause 6); the `with` turns it back into the exit.
    fn exit_as_unwind(&mut self, d: &DriveCtx<'p>, h: LocalId, out: &DriveOut) -> Res<()> {
        let is_exit = self.temp_local(
            MirTy::Bool,
            Rvalue::Binary(
                BinOp::Ge,
                Operand::local(out.code, MirTy::Int),
                Operand::Int(2),
            ),
        );
        let exit_bb = self.new_block();
        let join = self.new_block();
        self.branch_cold(Operand::local(is_exit, MirTy::Bool), exit_bb, join);
        self.cur = Some(exit_bb);
        let ex = self.frame_field_place(h, d.frame, HField::Exit)?;
        self.assign(ex, Rvalue::Use(Operand::local(out.code, MirTy::Int)));
        self.assign(
            Place::local(out.unw, MirTy::Ptr),
            Rvalue::Use(Operand::local(h, MirTy::Ptr)),
        );
        self.terminate(Terminator::Goto(join));
        self.cur = Some(join);
        Ok(())
    }

    /// The `Queue` place a queue built-in names, lowered to `(p, ty)` (an owned place or through
    /// a `&mut`), and the queue's type.
    fn queue_place((mut p, ty): (Place, Ty)) -> (Place, Ty) {
        let ty = match ty {
            Ty::Borrow(_, inner, _) => {
                p = p.project(PlaceElem::Deref(MirTy::Struct(LayoutId::QUEUE)));
                *inner
            }
            t => t,
        };
        (p, ty)
    }

    fn queue_field(q: &Place, i: usize) -> Place {
        q.clone().project(PlaceElem::Field(i, MirTy::Ptr))
    }

    fn link_of(k: LocalId) -> Place {
        let s = LayoutId::FRAME_HEADER;
        Place::field_of_ptr(k, s, mir::HDR_LINK, MirTy::Ptr)
    }

    /// `queue()`: an empty intrusive FIFO through each frame's link word, so queuing a
    /// continuation allocates nothing.
    pub(super) fn lower_queue_new(&mut self, expected: Option<&Ty>) -> ExprRes {
        let qty = MirTy::Struct(LayoutId::QUEUE);
        let q = self.temp(qty, Rvalue::ZeroInit(qty));
        let ty = match expected.map(|t| self.subst_ty(t)) {
            Some(t @ Ty::Queue(..)) => t,
            _ => Ty::NewQueue,
        };
        Ok(Lowered::of(Some(q), ty))
    }

    /// `push(q, k)`: `k`, lowered to `kop` before `q` to `q`, linked at the tail.
    pub(super) fn lower_push(&mut self, q: (Place, Ty), kop: Operand) -> ExprRes {
        let (q, _) = Self::queue_place(q);
        let k = self.temp_local(MirTy::Ptr, Rvalue::Use(kop));
        self.assign(Self::link_of(k), Rvalue::Use(Operand::NullPtr));
        let tail = self.temp_local(
            MirTy::Ptr,
            Rvalue::Use(Operand::Place(Self::queue_field(&q, 1))),
        );
        let nonempty = self.new_block();
        let empty = self.new_block();
        let join = self.new_block();
        self.branch(Operand::local(tail, MirTy::Ptr), nonempty, empty);
        self.cur = Some(nonempty);
        self.assign(
            Self::link_of(tail),
            Rvalue::Use(Operand::local(k, MirTy::Ptr)),
        );
        self.terminate(Terminator::Goto(join));
        self.cur = Some(empty);
        self.assign(
            Self::queue_field(&q, 0),
            Rvalue::Use(Operand::local(k, MirTy::Ptr)),
        );
        self.terminate(Terminator::Goto(join));
        self.cur = Some(join);
        self.assign(
            Self::queue_field(&q, 1),
            Rvalue::Use(Operand::local(k, MirTy::Ptr)),
        );
        Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
    }

    /// `pop(q)`, `q` lowered: the head, unlinked; an empty queue halts.
    pub(super) fn lower_pop(&mut self, q: (Place, Ty), span: Span) -> ExprRes {
        let (q, qty) = Self::queue_place(q);
        let Ty::Queue(t, k) = qty else {
            return Err(Outside::at("`pop` of a non-queue", span));
        };
        let head = self.temp_local(
            MirTy::Ptr,
            Rvalue::Use(Operand::Place(Self::queue_field(&q, 0))),
        );
        let ok = self.new_block();
        let empty = self.new_block();
        self.branch(Operand::local(head, MirTy::Ptr), ok, empty);
        self.cur = Some(empty);
        self.terminate(Terminator::Halt(Operand::Str(
            "pop from an empty queue".into(),
        )));
        self.cur = Some(ok);
        let next = self.temp_local(MirTy::Ptr, Rvalue::Use(Operand::Place(Self::link_of(head))));
        self.assign(
            Self::queue_field(&q, 0),
            Rvalue::Use(Operand::local(next, MirTy::Ptr)),
        );
        let clr = self.new_block();
        let join = self.new_block();
        self.branch(Operand::local(next, MirTy::Ptr), join, clr);
        self.cur = Some(clr);
        self.assign(Self::queue_field(&q, 1), Rvalue::Use(Operand::NullPtr));
        self.terminate(Terminator::Goto(join));
        self.cur = Some(join);
        let elem = Ty::Cont(t, k);
        Ok(Lowered::of(Some(Operand::local(head, MirTy::Ptr)), elem))
    }

    /// `drop_empty(q)`, `q` lowered: a non-empty queue halts.
    pub(super) fn lower_drop_empty(&mut self, q: (Place, Ty)) -> ExprRes {
        let (q, _) = Self::queue_place(q);
        let head = self.temp_local(
            MirTy::Ptr,
            Rvalue::Use(Operand::Place(Self::queue_field(&q, 0))),
        );
        let full = self.new_block();
        let ok = self.new_block();
        self.branch(Operand::local(head, MirTy::Ptr), full, ok);
        self.cur = Some(full);
        self.terminate(Terminator::Halt(Operand::Str(
            "drop_empty on a non-empty queue".into(),
        )));
        self.cur = Some(ok);
        Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
    }
}

/// What a `resume` needs before its value is lowered (`FnBuilder::resume_cont`).
pub(super) struct ResumeCont<'p> {
    drive: DriveCtx<'p>,
    with_frame: LocalId,
    k: Operand,
    /// The type the continuation takes: the value's expected type.
    pub(super) ty: Ty,
}
