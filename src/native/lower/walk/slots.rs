//! Continuation tables (core.md §1.3, §4; decision 352): `Slots` is `rt.c`'s slot table, a
//! `Waker` a (slot, generation) key, and `task(f)` a frame built in place from the table's
//! backing `Alloc`. The device ops a `Slots` submits are in `device.rs`.

use super::*;

/// `weir.slots`' fields holding the backing pair its state, slot array and tasks' frame chunks
/// come from.
const SLOTS_BACKING: usize = crate::layout::field_index(&crate::layout::SLOTS, "backing");
const SLOTS_ENV: usize = crate::layout::field_index(&crate::layout::SLOTS, "env");
/// `weir_rt_slot_next`'s answers (`NEXT_*` in rt.c) the lowering branches on: a continuation
/// taken, and none ready while some run.
const SLOT_NEXT_TAKEN: i64 = 1;
const SLOT_NEXT_WAIT: i64 = 2;

/// The fields of table place `table` holding its task frames' backing pair.
fn slots_backing(table: Place) -> (Place, Place) {
    let field = |i| table.clone().project(PlaceElem::Field(i, MirTy::Ptr));
    (field(SLOTS_BACKING), field(SLOTS_ENV))
}

impl LowerCtx<'_, '_> {
    /// The step function of a task running closure literal function `func` with environment
    /// `env`, stepped by the drive of a `with` frame of layout `frame`: two parameters, the
    /// environment copied into the frame (a literal in a loop reuses its environment local)
    /// and that `with` frame, and the closure's value as a `with` body's. Its first step with
    /// the cancel flag runs the literal's start guards (`task_starts`) in the task's frame and
    /// unwinds the cancel to the `with`, as a cancel at a suspension of the body does (R-Held
    /// clause 9).
    fn instantiate_task(
        &mut self,
        func: &str,
        env: LayoutId,
        frame: LayoutId,
        span: Span,
    ) -> Res<String> {
        let key = (func.to_string(), frame);
        if let Some(t) = self.task_fns.get(&key) {
            return Ok(t.clone());
        }
        let clos = (self.fn_index.get(func).map(|&i| &self.fns[i]))
            .ok_or_else(|| Outside::at("`task` of a closure still being lowered", span))?;
        if clos.params.len() != 1 {
            return Err(Outside::at("`task` of a closure taking capabilities", span));
        }
        let ret = clos.ret;
        let start = self.task_starts.get(func).cloned();
        let sym = self.fresh_sym(&format!("task.{func}"));
        self.task_fns.insert(key, sym.clone());
        self.mark_fn(&sym, FnRoles::FORCED | FnRoles::TASK);
        let mut fb = FnBuilder::new(self, sym.clone(), ret, FnShape::WithBody);
        let env_ty = MirTy::Struct(env);
        let e = fb.add_param(env_ty);
        let h = fb.add_param(MirTy::Ptr);
        let ep = fb.addr_of_place(Place::local(e, env_ty));
        let cancel = fb.cancel_flag();
        let (cancelled, run) = (fb.new_block(), fb.new_block());
        fb.branch_cold(Operand::local(cancel, MirTy::Bool), cancelled, run);
        fb.cur = Some(cancelled);
        if let Some(start) = start {
            let (_, unw) = fb.call_fallible(MirTy::Unit, Callee::Fn(start), vec![ep.clone()]);
            fb.check_unw(unw)?;
        }
        let cp = fb.frame_field_place(h, frame, HField::Cancel)?;
        fb.assign(cp, Rvalue::Use(Operand::Bool(true)));
        fb.emit_return_err(Operand::local(h, MirTy::Ptr));
        fb.cur = Some(run);
        let callee = Callee::Fn(func.to_string());
        let (dst, unw) = fb.call_fallible(ret, callee, vec![ep]);
        fb.check_unw(unw)?;
        fb.emit_return_ok(Operand::local(dst, ret));
        let f = fb.finish();
        self.push_fn(f);
        Ok(sym)
    }
}

impl<'p> FnBuilder<'_, '_, 'p> {
    /// `par[th] i in 0..n { b }`, its width already evaluated to `width` of type `width_ty`:
    /// `weir_rt_par` drives the branches through this site's wrapper `par.N`, a call of `b`'s
    /// function with its index, or, when a branch may wait in `slot_next`, a start or one step
    /// of its frame. The runtime runs no branch for a width below 1 and ends the run
    /// `inconclusive` for one above `MAX_PAR_BRANCHES` (R-Par clause 3), as the interpreter does.
    pub(super) fn lower_par(
        &mut self,
        cap: &str,
        var: &str,
        (width, width_ty): (Operand, Ty),
        body: &'p Block,
        span: Span,
    ) -> Res<(Option<Operand>, Ty)> {
        if self.lookup_cap(cap).is_none() {
            return Err(Outside::at(format!("unknown capability `{cap}`"), span));
        }
        // The runtime counts in `i64`: a fixed-width width saturates into it, and the wrapper
        // wraps the index back into the width's type, which holds every index below the width.
        let fixed = match &width_ty {
            Ty::Int => None,
            Ty::Fixed(it) => Some(*it),
            t => return Err(Outside::at(format!("a `par` width of type `{t}`"), span)),
        };
        let count = match fixed {
            None => width,
            Some(it) => {
                let (src, dst) = (NumTy::Int(it), NumTy::Int(IntTy::I64));
                let conv = Rvalue::Convert(ConvertKind::Sat, src, dst, coerce_int_op(it, width));
                Operand::local(self.temp_local(MirTy::Int, conv), MirTy::Int)
            }
        };
        let params = [(var.to_string(), width_ty.clone(), span)];
        let (func, env, _) =
            self.lower_closure_fn(&[], &params, &Ty::Unit, body, &[], true, span)?;
        let steps = self.cx.may_step_fn(&func);
        if steps {
            // The wrapper steps a frame of it, so the frame pass must lay one out even where
            // `may_step_fn` over-approximates (a body calling a function not settled yet).
            self.cx.mark_fn(&func, FnRoles::FORCED);
        }
        let wrapper = self.cx.fresh_sym("par");
        self.cx.mark_fn(&wrapper, FnRoles::PAR_BRANCH);
        let mut w = FnBuilder::new(self.cx, wrapper.clone(), MirTy::Bool, FnShape::Plain);
        w.at = self.at;
        let env_p = w.add_param(MirTy::Ptr);
        let idx = w.add_param(MirTy::Int);
        let frame = w.add_param(MirTy::Ptr);
        let first = w.add_param(MirTy::Bool);
        let unw_out = w.add_param(MirTy::Ptr);
        let local = |l| Operand::local(l, MirTy::Ptr);
        let out = Place {
            local: unw_out,
            proj: vec![PlaceElem::Deref(MirTy::Ptr)],
            ty: MirTy::Ptr,
        };
        let idx = Operand::local(idx, MirTy::Int);
        let idx = match fixed {
            None => idx,
            Some(it) => {
                let (src, dst) = (NumTy::Int(IntTy::I64), NumTy::Int(it));
                let conv = Rvalue::Convert(ConvertKind::Wrap, src, dst, idx);
                let l = w.temp_local(MirTy::Fixed(it), conv);
                Operand::local(l, MirTy::Fixed(it))
            }
        };
        let args = vec![local(env_p), idx];
        if !steps {
            let (_, unw) = w.call_fallible(MirTy::Unit, Callee::Fn(func.clone()), args);
            w.assign(out, Rvalue::Use(local(unw)));
            w.emit_return_ok(Operand::Bool(false));
        } else {
            let start = w.new_block();
            let step = w.new_block();
            w.branch(Operand::local(first, MirTy::Bool), start, step);
            w.cur = Some(start);
            w.push_stmt(MirStmt::StepStart {
                func: func.clone(),
                frame: local(frame),
                args,
                linked: false,
            });
            w.assign(out.clone(), Rvalue::Use(Operand::NullPtr));
            w.emit_return_ok(Operand::Bool(true));
            w.cur = Some(step);
            let susp = w.new_local(MirTy::Bool);
            let dst = w.new_local(MirTy::Unit);
            let unw = w.new_local(MirTy::Ptr);
            w.push_stmt(MirStmt::StepCall {
                susp,
                dst: Place::local(dst, MirTy::Unit),
                code: None,
                unw,
                func: func.clone(),
                frame: local(frame),
                cancel: Operand::Bool(false),
                via: None,
            });
            // A waiting branch reports no unwind: null is stored either way.
            let waits = w.new_block();
            let finished = w.new_block();
            w.branch(Operand::local(susp, MirTy::Bool), waits, finished);
            w.cur = Some(waits);
            w.assign(out.clone(), Rvalue::Use(Operand::NullPtr));
            w.emit_return_ok(Operand::Bool(true));
            w.cur = Some(finished);
            w.assign(out, Rvalue::Use(local(unw)));
            w.emit_return_ok(Operand::Bool(false));
        }
        let mfn = w.finish();
        self.cx.push_fn(mfn);
        let size = self.new_local(MirTy::Int);
        let align = self.new_local(MirTy::Int);
        let (size_rv, align_rv) = if steps {
            (Rvalue::FrameSize(func.clone()), Rvalue::FrameAlign(func))
        } else {
            (Rvalue::Use(Operand::Int(0)), Rvalue::Use(Operand::Int(1)))
        };
        self.assign(Place::local(size, MirTy::Int), size_rv);
        self.assign(Place::local(align, MirTy::Int), align_rv);
        let branch = self.temp_local(MirTy::Ptr, Rvalue::Use(Operand::FnAddr(wrapper)));
        let blocker = (self.clause_self.is_none()).then(|| "its handler".to_string());
        let threadable = blocker.is_none();
        let asks = body.begins_at_next();
        let works = body.is_worker()
            && !crate::check::any_expr(body, |e| matches!(&e.kind, ExprKind::Var(v) if v == var));
        self.cx.pars.push(ParVerdict { span, blocker });
        let unw = self.new_local(MirTy::Ptr);
        self.rt(
            Some(Place::local(unw, MirTy::Ptr)),
            RtFn::Par,
            vec![
                count,
                Operand::local(branch, MirTy::Ptr),
                env,
                Operand::local(size, MirTy::Int),
                Operand::local(align, MirTy::Int),
                // Bit 0: on threads; bit 1: a branch begins at a `slot_next` (rt.c `PAR_ASKS`); bit 2:
                // each is the same worker of one table (`PAR_WORKS`).
                Operand::Fixed(
                    IntTy::U8,
                    i128::from(threadable) | i128::from(asks) << 1 | i128::from(works) << 2,
                ),
            ],
        );
        // An abort no branch caught halts (R-Par clause 9), as in the interpreter.
        let (esc, ok) = (self.new_block(), self.new_block());
        self.branch_cold(Operand::local(unw, MirTy::Ptr), esc, ok);
        self.cur = Some(esc);
        self.rt(None, RtFn::ParEscape, Vec::new());
        self.terminate(Terminator::Unreachable);
        self.cur = Some(ok);
        Ok((Some(Operand::Unit), Ty::Unit))
    }

    fn slots_ret(op: Operand, ty: Ty) -> ExprRes {
        Ok(Lowered::of(Some(op), ty))
    }

    /// The address of the table a slot built-in names (`self.f`, or through a borrow).
    pub(super) fn table_addr(&mut self, e: &'p Expr) -> Res<(Operand, Ty)> {
        let (mut p, ty) = self.lower_place(e)?;
        let ty = match ty {
            Ty::Borrow(_, inner, _) => {
                p = p.project(PlaceElem::Deref(MirTy::Struct(LayoutId::SLOTS)));
                *inner
            }
            t => t,
        };
        Ok((self.addr_of_place(p), ty))
    }

    /// A waker operand's address, for the runtime calls that read it.
    pub(super) fn waker_addr(&mut self, w: Operand) -> Operand {
        let wty = MirTy::Struct(LayoutId::WAKER);
        let l = self.temp_local(wty, Rvalue::Use(w));
        self.addr_of_place(Place::local(l, wty))
    }

    /// `slots[c]()`: a table whose state (taken here by `weir_rt_slots_init`), slot array and
    /// tasks' frame chunks come through `c`'s backing pair, its clauses run (R-FrameAlloc clause
    /// 1); the root's is a null pair (its task frames are heap frames).
    pub(super) fn lower_slots_new(
        &mut self,
        caps: &'p [CapArg],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        let c = (caps.first()).ok_or_else(|| Outside::at("`slots()` with no `Alloc`", span))?;
        let (cid, cptr) = self.resolve_cap_arg(c)?;
        let pair = match cid {
            CapId::Root(RootEffect::Alloc) => None,
            _ => Some(self.backing_pair(&cid, &cptr, span)?),
        };
        let sty = MirTy::Struct(LayoutId::SLOTS);
        let t = self.temp_local(sty, Rvalue::ZeroInit(sty));
        if let Some((backing, env)) = pair {
            let (bp, ep) = slots_backing(Place::local(t, sty));
            self.assign(bp, Rvalue::Use(backing));
            self.assign(ep, Rvalue::Use(env));
        }
        let ta = self.addr_of_place(Place::local(t, sty));
        // The table's state comes through `c`'s backing, the root heap's for the root `Alloc`.
        self.note_alloc("slots table", &cid, span);
        self.rt(None, RtFn::SlotsInit, vec![ta]);
        let ty = match expected.map(|t| self.subst_ty(t)) {
            Some(t @ Ty::Slots(..)) => t,
            _ => Ty::NewSlots,
        };
        Self::slots_ret(Operand::local(t, sty), ty)
    }

    pub(super) fn lower_slot_builtin(
        &mut self,
        op: SlotOp,
        args: &'p [Expr],
        span: Span,
    ) -> ExprRes {
        let mut ops = Vec::new();
        for a in &args[1..] {
            let Some(op) = self.lower_expr(a, None)? else {
                return Ok(Lowered::of(None, Ty::Never));
            };
            ops.push(op);
        }
        let (t, tty) = self.table_addr(&args[0])?;
        let cont = match tty {
            Ty::Slots(c, k) => Ty::Cont(c, k),
            _ => return Err(Outside::at(format!("`{}` of a non-table", op.name()), span)),
        };
        let mut ops = ops.into_iter();
        let (val, ty) = match op {
            SlotOp::New => {
                let wty = MirTy::Struct(LayoutId::WAKER);
                let w = self.new_local(wty);
                let wa = self.addr_of_place(Place::local(w, wty));
                self.rt(None, RtFn::SlotNew, vec![t, wa]);
                (Operand::local(w, wty), Ty::Waker)
            }
            SlotOp::Park => {
                let w = ops.next().expect("waker");
                let k = ops.next().expect("continuation");
                let wa = self.waker_addr(w);
                self.note_shield(&args[2], &k, span)?;
                // In a program with groups, a clause's park marks the slot and readies a task of a
                // cancelled group at once; a `finally`'s marks it and parks what it took from the
                // table plainly (rt.c). With no group, the plain park.
                if self.cx.groups.word && self.in_clause {
                    let (body, goff) = self.mark_operands(span)?;
                    self.rt(None, RtFn::SlotParkGroup, vec![t, wa, k, body, goff]);
                } else {
                    self.slot_mark(&t, &wa, &k, span)?;
                    self.rt(None, RtFn::SlotPark, vec![t, wa, k]);
                }
                (Operand::Unit, Ty::Unit)
            }
            SlotOp::Wake => {
                let w = ops.next().expect("waker");
                let wa = self.waker_addr(w);
                let woke = self.rt_value(MirTy::Bool, RtFn::SlotWake, vec![t, wa]);
                (woke, Ty::Bool)
            }
            SlotOp::PushReady => {
                let k = ops.next().expect("continuation");
                self.note_shield(&args[1], &k, span)?;
                self.rt(None, RtFn::SlotPushReady, vec![t, k]);
                (Operand::Unit, Ty::Unit)
            }
            SlotOp::Next => {
                let retry = self.new_block();
                self.terminate(Terminator::Goto(retry));
                self.cur = Some(retry);
                let r = self.rt_value(MirTy::Int, RtFn::SlotNext, vec![t]);
                let wait = self.temp(
                    MirTy::Bool,
                    Rvalue::Binary(BinOp::Eq, r.clone(), Operand::Int(SLOT_NEXT_WAIT)),
                );
                let waits = self.new_block();
                let go = self.new_block();
                self.branch_cold(wait, waits, go);
                self.cur = Some(waits);
                if self.par_branch {
                    // The `par` driver steps the other branches, then this one asks again.
                    let again = self.new_block();
                    let at = self.at;
                    self.note_cost(|| crate::native::cost::Note::Suspends {
                        what: "a `par` branch waiting for a slot".into(),
                        at,
                    });
                    self.terminate(Terminator::Suspend { resume: again });
                    self.cur = Some(again);
                    self.terminate(Terminator::Goto(retry));
                } else {
                    self.rt(None, RtFn::Deadlock, Vec::new());
                    self.terminate(Terminator::Unreachable);
                }
                self.cur = Some(go);
                let took = self.temp(
                    MirTy::Bool,
                    Rvalue::Binary(BinOp::Eq, r, Operand::Int(SLOT_NEXT_TAKEN)),
                );
                (took, Ty::Bool)
            }
            SlotOp::Take | SlotOp::TakeParked => {
                let f = if op == SlotOp::Take {
                    RtFn::SlotTake
                } else {
                    RtFn::SlotTakeParked
                };
                (self.rt_value(MirTy::Ptr, f, vec![t]), cont)
            }
            SlotOp::Done => {
                self.rt(None, RtFn::SlotDone, vec![t]);
                (Operand::Unit, Ty::Unit)
            }
            SlotOp::Parked => {
                let parked = self.rt_value(MirTy::Bool, RtFn::SlotParked, vec![t]);
                (parked, Ty::Bool)
            }
            SlotOp::Drop => {
                self.rt(None, RtFn::SlotDrop, vec![t]);
                (Operand::Unit, Ty::Unit)
            }
            SlotOp::Reap => {
                let n = self.rt_value(MirTy::Int, RtFn::SlotReap, vec![t]);
                (n, Ty::Int)
            }
            SlotOp::Inflight => {
                let n = self.rt_value(MirTy::Int, RtFn::SlotInflight, vec![t]);
                (n, Ty::Int)
            }
            SlotOp::Enabled => {
                let n = self.rt_value(MirTy::Int, RtFn::SlotEnabled, vec![t]);
                (n, Ty::Int)
            }
            SlotOp::Timed => {
                let n = self.rt_value(MirTy::Int, RtFn::SlotTimed, vec![t]);
                (n, Ty::Int)
            }
            SlotOp::ReapAt | SlotOp::BytesAt | SlotOp::UntilAt => {
                let i = ops.next().expect("index");
                let f = match op {
                    SlotOp::ReapAt => RtFn::SlotReapAt,
                    SlotOp::UntilAt => RtFn::SlotUntilAt,
                    _ => RtFn::SlotBytesAt,
                };
                let n = self.rt_value(MirTy::Int, f, vec![t, i]);
                (n, Ty::Int)
            }
            SlotOp::FailAt | SlotOp::ShortAt | SlotOp::LabelAt | SlotOp::EndAt => {
                let i = ops.next().expect("index");
                let x = ops.next().expect("errno, draw or peer");
                let f = match op {
                    SlotOp::FailAt => RtFn::SlotFailAt,
                    SlotOp::ShortAt => RtFn::SlotShortAt,
                    SlotOp::EndAt => RtFn::SlotEndAt,
                    _ => RtFn::SlotLabelAt,
                };
                let n = self.rt_value(MirTy::Int, f, vec![t, i, x]);
                (n, Ty::Int)
            }
            SlotOp::Cancel => {
                let w = ops.next().expect("waker");
                let wa = self.waker_addr(w);
                self.rt(None, RtFn::SlotCancel, vec![t, wa]);
                (Operand::Unit, Ty::Unit)
            }
            SlotOp::CancelAll => {
                self.rt(None, RtFn::SlotCancelAll, vec![t]);
                (Operand::Unit, Ty::Unit)
            }
            SlotOp::Label => {
                let l = ops.next().expect("label");
                (
                    self.rt_value(MirTy::Int, RtFn::SlotLabel, vec![t, l]),
                    Ty::Int,
                )
            }
            SlotOp::Kill => {
                let l = ops.next().expect("label");
                self.rt(None, RtFn::SlotKill, vec![t, l]);
                (Operand::Unit, Ty::Unit)
            }
            SlotOp::Killed => {
                let k = self.rt_value(MirTy::Bool, RtFn::SlotKilled, vec![t]);
                (k, Ty::Bool)
            }
            // R-Device clause 15: a group is a slot of the table (rt.c `weir_rt_slot_group`).
            SlotOp::Group => {
                let wty = MirTy::Struct(LayoutId::WAKER);
                let g = self.new_local(wty);
                let ga = self.addr_of_place(Place::local(g, wty));
                self.rt(None, RtFn::SlotGroup, vec![t, ga]);
                (Operand::local(g, wty), Ty::Group)
            }
            SlotOp::GroupJoin => {
                let g = ops.next().expect("group");
                let k = ops.next().expect("continuation");
                // The group's slot keeps the joiner's group word, which a cancel of that group
                // reads to cancel this one too (rt.c `weir_rt_slot_group_cancel`).
                let (body, goff) = if self.cx.groups.word {
                    self.mark_operands(span)?
                } else {
                    (Operand::NullPtr, Operand::Int(0))
                };
                self.rt(None, RtFn::SlotGroupJoin, vec![t, g, k, body, goff]);
                (Operand::Unit, Ty::Unit)
            }
            SlotOp::GroupClose => {
                let g = ops.next().expect("group");
                let ga = self.waker_addr(g);
                self.rt(None, RtFn::SlotGroupClose, vec![t, ga]);
                (Operand::Unit, Ty::Unit)
            }
            SlotOp::GroupCancel => {
                let g = ops.next().expect("group");
                self.rt(None, RtFn::SlotGroupCancel, vec![t, g]);
                (Operand::Unit, Ty::Unit)
            }
            SlotOp::GroupCancelled => {
                let c = if self.cx.groups.running {
                    let (h, frame, _, _) = self.clause_self.ok_or_else(|| {
                        Outside::at("`slot_group_cancelled` outside a clause", span)
                    })?;
                    let running = self.frame_field_place(h, frame, HField::Running)?;
                    let args = vec![t, Operand::Place(running), self.cx.group_offset()];
                    let cancelled = self.rt_value(MirTy::Bool, RtFn::SlotGroupCancelled, args);
                    if self.cx.groups.shield && self.clause_suspends {
                        // A suspension a `shield` covers reads its group as not cancelled.
                        let sh = self.frame_field_place(h, frame, HField::Shield)?;
                        let answer = Place::local(self.new_local(MirTy::Bool), MirTy::Bool);
                        self.assign(answer.clone(), Rvalue::Use(cancelled));
                        let (covered, join) = (self.new_block(), self.new_block());
                        self.branch_cold(Operand::Place(sh), covered, join);
                        self.cur = Some(covered);
                        self.assign(answer.clone(), Rvalue::Use(Operand::Bool(false)));
                        self.terminate(Terminator::Goto(join));
                        self.cur = Some(join);
                        Operand::Place(answer)
                    } else {
                        cancelled
                    }
                } else {
                    // No task has a group: none's is cancelled.
                    Operand::Bool(false)
                };
                (c, Ty::Bool)
            }
            SlotOp::JoinedParked => {
                let any = self.rt_value(MirTy::Bool, RtFn::SlotJoinedParked, vec![t]);
                (any, Ty::Bool)
            }
            SlotOp::TakeJoinedParked => {
                let k = self.rt_value(MirTy::Ptr, RtFn::SlotTakeJoinedParked, vec![t]);
                (k, cont)
            }
        };
        Self::slots_ret(val, ty)
    }

    /// In a program with groups (`Groups`), before continuation `k` is parked or submitted under
    /// the key at `wa` in the table at `t`: the slot keeps `k`'s group (rt.c `weir_rt_slot_mark`),
    /// which the group scans read instead of a parked frame another thread may free. `k` is the
    /// `with` body's frame, which has no task header, or a task's.
    pub(super) fn slot_mark(
        &mut self,
        t: &Operand,
        wa: &Operand,
        k: &Operand,
        span: Span,
    ) -> Res<()> {
        if !self.cx.groups.word {
            return Ok(());
        }
        let (body, goff) = self.mark_operands(span)?;
        self.rt(
            None,
            RtFn::SlotMark,
            vec![t.clone(), wa.clone(), k.clone(), body, goff],
        );
        Ok(())
    }

    /// Before the clause's own continuation `e`, at `k`, is parked, readied or submitted, in a
    /// program with groups and some `shield`: its task's group word says whether a `shield` covers
    /// the suspension, so a cancel of the group passes it over (rt.c `weir_rt_slot_shield`). A
    /// new task's frame (`task(f)`) suspends nowhere yet.
    pub(super) fn note_shield(&mut self, e: &Expr, k: &Operand, span: Span) -> Res<()> {
        if !(self.cx.groups.shield && self.clause_suspends && matches!(e.kind, ExprKind::Var(_))) {
            return Ok(());
        }
        let (h, frame, _, _) =
            (self.clause_self).ok_or_else(|| Outside::at("a park outside a clause", span))?;
        let sh = self.frame_field_place(h, frame, HField::Shield)?;
        let (body, goff) = self.mark_operands(span)?;
        self.rt(
            None,
            RtFn::SlotShield,
            vec![k.clone(), body, goff, Operand::Place(sh)],
        );
        Ok(())
    }

    /// What rt.c reads a continuation's group word with (`group_word`): the frame of the `with`
    /// body of the handler whose clause or `finally` runs here, and the task header's group
    /// offset.
    fn mark_operands(&mut self, span: Span) -> Res<(Operand, Operand)> {
        let (h, frame, _, _) =
            (self.clause_self).ok_or_else(|| Outside::at("a park outside a clause", span))?;
        let body = self.frame_field_place(h, frame, HField::Body)?;
        Ok((Operand::Place(body), self.cx.group_offset()))
    }

    /// `task(f)` in a clause: the task's frame a chunk through the table's backing pair (the
    /// root's: the heap), started with
    /// `f`'s environment and this handler's `with` frame and headed by its step function, ready
    /// to be resumed like a body. `task_in(g, f)`'s task first counts in group `g`, which its
    /// header names (R-Device clause 15); in a program with `task_in`, a `task(f)`'s names none.
    pub(super) fn lower_task(
        &mut self,
        f: &'p Expr,
        group: Option<&'p Expr>,
        span: Span,
    ) -> ExprRes {
        let ExprKind::Var(x) = &f.kind else {
            return Err(Outside::at("`task` of a non-variable", span));
        };
        let vb = (self.lookup_var(x).cloned())
            .ok_or_else(|| Outside::at(format!("unknown callback `{x}`"), span))?;
        let clos = (vb.closure.clone()).ok_or_else(|| {
            Outside::at("`task` of a callback not specialised to a literal", span)
        })?;
        let env = (self.cx.closure_envs.get(&clos.func).cloned())
            .ok_or_else(|| Outside::at("`task` of a callback with no environment", span))?;
        let vp = self.var_place(&vb)?;
        let env_ptr = self.closure_env(&clos, Operand::Place(vp))?;
        let (self_lid, frame, hdecl, _) = self
            .clause_self
            .ok_or_else(|| Outside::at("`task` outside a clause", span))?;
        let task_fn = self.cx.instantiate_task(&clos.func, env, frame, span)?;
        let field = (hdecl.fields.iter().find(|f| matches!(f.ty, Ty::Slots(..))))
            .ok_or_else(|| Outside::at("`task` in a handler with no `Slots` field", span))?;
        let table = self.frame_field_place(self_lid, frame, HField::State(&field.name))?;
        // The count goes up before the frame is taken, as the interpreter's `group_enter`.
        let word = match group {
            // No `with` of the program installs a handler with a `Group` field, so no group
            // exists to name (`Groups::of`) and the task header has no word for one.
            Some(_) if !self.cx.groups.word => {
                let why = "`task_in` in a program that installs no handler holding a `Group`";
                self.terminate(Terminator::Halt(Operand::Str(why.into())));
                return Ok(Lowered::of(None, Ty::Never));
            }
            Some(g) => {
                let Some(g) = self.lower_expr(g, None)? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let t = self.addr_of_place(table.clone());
                Some(self.rt_value(MirTy::Int, RtFn::GroupEnter, vec![t, g]))
            }
            None => self.cx.groups.word.then_some(Operand::Int(0)),
        };
        let (bp, ep) = slots_backing(table);
        let backing = self.temp(MirTy::Ptr, Rvalue::Use(Operand::Place(bp)));
        let chunk_env = self.temp(MirTy::Ptr, Rvalue::Use(Operand::Place(ep)));
        let fp = self.new_local(MirTy::Ptr);
        let in_chunk = self.new_block();
        let in_heap = self.new_block();
        let join = self.new_block();
        self.branch(backing.clone(), in_chunk, in_heap);
        self.cur = Some(in_chunk);
        self.assign(
            Place::local(fp, MirTy::Ptr),
            Rvalue::ChunkFrame {
                backing: backing.clone(),
                env: chunk_env.clone(),
                func: task_fn.clone(),
            },
        );
        self.terminate(Terminator::Goto(join));
        self.cur = Some(in_heap);
        self.assign(
            Place::local(fp, MirTy::Ptr),
            Rvalue::HeapAllocFrame(task_fn.clone()),
        );
        self.terminate(Terminator::Goto(join));
        self.cur = Some(join);
        let ep = self.temp_local(MirTy::Ptr, Rvalue::Use(env_ptr));
        let env_ty = MirTy::Struct(env);
        let env_val = Place {
            local: ep,
            proj: vec![PlaceElem::Deref(env_ty)],
            ty: env_ty,
        };
        let fpo = Operand::local(fp, MirTy::Ptr);
        self.push_stmt(MirStmt::StepStart {
            func: task_fn.clone(),
            frame: fpo.clone(),
            args: vec![
                Operand::Place(env_val),
                Operand::local(self_lid, MirTy::Ptr),
            ],
            linked: false,
        });
        let step_f = Self::task_header(fp, mir::TASK_STEP);
        let size_f = Self::task_header(fp, mir::TASK_SIZE);
        self.assign(size_f, Rvalue::FrameSize(task_fn.clone()));
        self.assign(step_f, Rvalue::Use(Operand::FnAddr(task_fn)));
        let backing_f = Self::task_header(fp, mir::TASK_BACKING);
        self.assign(backing_f, Rvalue::Use(backing));
        let env_f = Self::task_header(fp, mir::TASK_ENV);
        self.assign(env_f, Rvalue::Use(chunk_env));
        if let (Some(gp), Some(w)) = (self.task_group(fp), word) {
            self.assign(gp, Rvalue::Use(w));
        }
        Self::slots_ret(fpo, Ty::Cont(Box::new(Ty::Unit), Kind::Once))
    }
}
