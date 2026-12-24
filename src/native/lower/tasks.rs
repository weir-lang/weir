//! Task frames and the stepping facts the runtime protocols read: a frame's task header, one
//! step of a continuation a drive resumes, frame chunks and where a finished frame goes back,
//! and a suspending installation as the code that drives its body sees it.

use super::*;
use crate::check::any_expr;

/// One installation of a suspending handler, as the code that drives its body sees it.
#[derive(Clone)]
pub(super) struct DriveCtx<'p> {
    pub(super) hdecl: &'p HandlerDecl,
    pub(super) inst: Inst,
    /// The `with` frame's struct layout.
    pub(super) frame: LayoutId,
    /// The `with` body's step function.
    pub(super) body_fn: String,
    pub(super) ans_ty: Ty,
    pub(super) ans_mty: MirTy,
    /// The body may suspend to a handler installed outside this `with`.
    pub(super) outward: bool,
    /// The handler makes tasks: a continuation it resumes is its body's or a task's frame.
    pub(super) tasks: bool,
    /// The body has structured exits past the `with`: one leaving a resumed body is carried
    /// to the `with` as an unwind aimed at it, its exit code in `s.exit` (W-Exit clause 6).
    pub(super) exits: bool,
}

/// What one drive of a body ended with, as a `with` body call would return it, and whether a
/// prelude executor cancelled the suspension (the run halts once the cancel has unwound).
pub(super) struct DriveOut {
    /// The instance whose clauses the drive runs (`LowerCtx::in_shield`).
    pub(super) inst: Inst,
    pub(super) dst: LocalId,
    pub(super) code: LocalId,
    pub(super) unw: LocalId,
    pub(super) halt: Option<LocalId>,
}

/// What a program's task groups (R-Device clause 15) need of its frames: a group word in every
/// task header where some `task_in` is written and some `with` installs a handler with a `Group`
/// field (`mir::TASK_GROUP`), and, where some `slot_group_cancelled` is written too, the
/// task a table's drive steps on this thread (`HField::Running`), which it reads. A `Group` lives
/// only in such a field between its `slot_group` and its close (R-Held clause 11's placement), so
/// a program installing none forks no task into a group: std::task's programs that open no
/// scope lay out what they did before groups; its `task_in` is then refused (`lower_task`).
#[derive(Clone, Copy, Default)]
pub(super) struct Groups {
    pub(super) word: bool,
    pub(super) running: bool,
    /// Some `shield` is written, so a task's group word also says whether one covers its
    /// suspension (rt.c `GROUP_SHIELDED`).
    pub(super) shield: bool,
}

impl Groups {
    pub(super) fn of(idx: &Index<'_>) -> Self {
        let writes = |b: Builtin| {
            program_has(idx, |e| {
                matches!(&e.kind, ExprKind::Call { callee, .. }
                    if Builtin::from_name(callee) == Some(b))
            })
        };
        let holds_group = program_has(idx, |e| {
            matches!(&e.kind, ExprKind::With { handler, .. }
                if idx.handler(handler).is_some_and(|h| h.fields.iter().any(|f| f.ty == Ty::Group)))
        });
        let word = holds_group && writes(Builtin::TaskIn);
        Groups {
            word,
            running: word && writes(Builtin::Slot(SlotOp::GroupCancelled)),
            shield: word && program_has(idx, |e| matches!(e.kind, ExprKind::Shield(_))),
        }
    }
}

/// Whether an expression `p` holds of is written in some function, clause, `finally` or drop
/// body of the program.
pub(super) fn program_has(idx: &Index<'_>, p: impl Fn(&Expr) -> bool) -> bool {
    let prog = idx.program();
    prog.fns.iter().any(|f| any_expr(&f.body, &p))
        || prog.handlers.iter().any(|h| {
            h.clauses.iter().any(|c| any_expr(&c.body, &p))
                || h.finally.as_ref().is_some_and(|b| any_expr(b, &p))
        })
        || (prog.structs.iter()).any(|s| s.drop.as_ref().is_some_and(|d| any_expr(&d.body, &p)))
}

impl LowerCtx<'_, '_> {
    /// The task header's group word field, in a program with groups (`Groups`).
    pub(super) fn group_field(&self) -> Option<usize> {
        (self.groups.word).then_some(mir::TASK_GROUP)
    }

    /// The group word's byte offset in a task header, which rt.c reads continuations' groups at;
    /// 0 where no task has a group.
    pub(super) fn group_offset(&self) -> Operand {
        let off =
            (self.group_field()).map_or(0, |i| self.layouts[LayoutId::TASK_HEADER].offsets()[i]);
        Operand::Int(off as i64)
    }
}

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    /// The local the step's cancel flag lands in at each entry.
    pub(super) fn cancel_flag(&mut self) -> LocalId {
        if let Some(c) = self.cancel_local {
            return c;
        }
        let c = self.new_local(MirTy::Bool);
        self.cancel_local = Some(c);
        c
    }

    /// Whether the body of a `with` here, of handler arguments `args`, can suspend to a handler
    /// installed outside this function: through a capability in scope, or a closure value in
    /// scope that `args` or `body` names, the one way either calls it. A closure it never names
    /// cannot suspend it, so one calling a recursion still being lowered makes no step function
    /// of a `with` beside it (issue #11; decision 10098).
    pub(super) fn body_may_suspend_outward(&self, args: &[Expr], body: &Block) -> bool {
        let text = format!("{args:?}{body:?}");
        let names = super::closures::ident_tokens(&text);
        self.caps_suspend_past(|_| false) || self.closures_suspend(|n| names.contains(n))
    }

    /// Whether a capability in scope here, but a handler `skip` names, may suspend.
    fn caps_suspend_past(&self, skip: impl Fn(&HandlerInst) -> bool) -> bool {
        self.cap_scopes.iter().flatten().any(|(_, b)| {
            self.cx.cap_suspends(&b.id) && !matches!(&b.id, CapId::User(i) if skip(i))
        })
    }

    /// Whether a closure value in scope whose name `named` accepts may suspend.
    fn closures_suspend(&self, named: impl Fn(&str) -> bool) -> bool {
        (self.scopes.iter().flatten())
            .any(|(n, v)| named(n) && v.closure.as_ref().is_some_and(|c| c.suspends))
    }

    /// Whether a drive of `d` here may see its body suspend past it: to a handler installed
    /// outside the `with`, in scope here or beyond this function. The body calls only the
    /// closures in scope at its `with` that it names, which `d.outward` counted there.
    pub(super) fn drive_outward(&self, d: &DriveCtx<'p>) -> bool {
        d.outward || self.caps_suspend_past(|i| i == &*d.inst)
    }

    /// The environment pointer to call closure literal `clos` with; `value` is the closure.
    pub(super) fn closure_env(&mut self, clos: &ClosureInfo, value: Operand) -> Res<Operand> {
        match clos.env_local {
            Some(l) => {
                let ty = self.locals[l.0 as usize];
                Ok(self.addr_of_place(Place::local(l, ty)))
            }
            None => {
                let Operand::Place(mut p) = value else {
                    return Err("a specialised callback is not a place".to_string().into());
                };
                p.proj.push(PlaceElem::Field(1, MirTy::Ptr));
                p.ty = MirTy::Ptr;
                Ok(Operand::Place(p))
            }
        }
    }

    /// Whether capability argument `c` is a suspending one supplied inside a `shield`.
    pub(super) fn cap_arg_shielded(&self, c: &CapArg) -> bool {
        match &c.kind {
            CapArgKind::Name(n) => self
                .lookup_cap(n)
                .is_some_and(|b| b.shielded && self.cx.cap_suspends(&b.id)),
            CapArgKind::Region(..) => false,
        }
    }

    /// Field `i` of the task header (`mir::TASK_EXTRA`) of the frame at `fp`.
    pub(super) fn task_header(fp: LocalId, i: usize) -> Place {
        let ty = mir::header_fields(true, false)[i];
        Place::field_of_ptr(fp, LayoutId::TASK_HEADER, i, ty)
    }

    /// The group word of the task header of the frame at `fp`, in a program that writes
    /// `task_in` (`LowerCtx::group_field`).
    pub(super) fn task_group(&self, fp: LocalId) -> Option<Place> {
        let i = self.cx.group_field()?;
        Some(Place::field_of_ptr(
            fp,
            LayoutId::TASK_HEADER,
            i,
            MirTy::Int,
        ))
    }

    /// One step of a continuation a drive of `d` resumes: its `with` body's frame steps the
    /// body function; a task's frame (a task-making handler's) the step function its header
    /// names, whose first step with the cancel flag runs the task's start guards and unwinds
    /// to the `with` (`LowerCtx::instantiate_task`). Returns the frame's local and whether it
    /// is the body's: a frame that is not is a task's, which the drive frees once done.
    pub(super) fn emit_cont_dispatch(
        &mut self,
        d: &DriveCtx<'p>,
        h: LocalId,
        frame: &Operand,
        step: &dyn Fn(Option<Operand>) -> MirStmt,
        was: Option<LocalId>,
    ) -> Res<(LocalId, LocalId)> {
        let tf = self.temp_local(MirTy::Ptr, Rvalue::Use(frame.clone()));
        let tfo = Operand::local(tf, MirTy::Ptr);
        let body = self.frame_field_place(h, d.frame, HField::Body)?;
        let is_body = self.temp_local(
            MirTy::Bool,
            Rvalue::Binary(BinOp::Eq, tfo, Operand::Place(body)),
        );
        let body_bb = self.new_block();
        let task_bb = self.new_block();
        let join = self.new_block();
        self.branch(Operand::local(is_body, MirTy::Bool), body_bb, task_bb);
        self.cur = Some(body_bb);
        // The body runs under what the drive's caller runs under, a clause after its step under
        // no task (`set_running`).
        if let Some(was) = was {
            self.set_running(d, h, Operand::local(was, MirTy::Ptr))?;
        }
        self.push_stmt(step(None));
        self.set_running(d, h, Operand::NullPtr)?;
        self.terminate(Terminator::Goto(join));
        self.cur = Some(task_bb);
        if d.tasks {
            let sf = self.temp_local(
                MirTy::Ptr,
                Rvalue::Use(Operand::Place(Self::task_header(tf, mir::TASK_STEP))),
            );
            // The task this thread steps, which `slot_group_cancelled` reads in the task's
            // in-place clauses and in the clause the drive runs after the step (`set_running`).
            self.set_running(d, h, Operand::local(tf, MirTy::Ptr))?;
            self.push_stmt(step(Some(Operand::local(sf, MirTy::Ptr))));
            self.terminate(Terminator::Goto(join));
        } else {
            self.terminate(Terminator::Unreachable);
        }
        self.cur = Some(join);
        Ok((tf, is_body))
    }

    /// Sets the task `d`'s drive steps on this thread to `v` (`HField::Running`), in a program
    /// that reads it (`Groups::running`). As the interpreter's `running_group`: a task's step and
    /// the clause the drive runs after it (which captured its continuation) read the task; after
    /// the body's step, the clause reads none; the body's step and the drive's caller read what
    /// the drive's caller read, which the drive keeps (`running_was`) and puts back as it ends or
    /// suspends outward.
    pub(super) fn set_running(&mut self, d: &DriveCtx<'p>, h: LocalId, v: Operand) -> Res<()> {
        if self.cx.groups.running && d.tasks {
            let p = self.frame_field_place(h, d.frame, HField::Running)?;
            self.assign(p, Rvalue::Use(v));
        }
        Ok(())
    }

    /// Reads into `was` (made once, `None` where no drive reads it) what the drive's caller runs
    /// under (`set_running`), as the drive of `frame` starts or resumes. Where that is `frame`
    /// itself, the caller is the clause that captured it and now drives it (`resume k`, `cancel
    /// k`): its continuation spent, the clause reads no task after (the interpreter's
    /// `running_group` stops at the clause, its `group_of` of a continuation no longer fresh
    /// `None`), and the drive never puts back a frame it may have freed.
    pub(super) fn running_was(
        &mut self,
        d: &DriveCtx<'p>,
        h: LocalId,
        frame: &Operand,
        was: Option<LocalId>,
    ) -> Res<Option<LocalId>> {
        if !(self.cx.groups.running && d.tasks) {
            return Ok(None);
        }
        let was = was.unwrap_or_else(|| self.new_local(MirTy::Ptr));
        let p = self.frame_field_place(h, d.frame, HField::Running)?;
        let r = self.temp_local(MirTy::Ptr, Rvalue::Use(Operand::Place(p)));
        let r = Operand::local(r, MirTy::Ptr);
        let own = self.temp_local(
            MirTy::Bool,
            Rvalue::Binary(BinOp::Eq, r.clone(), frame.clone()),
        );
        let (own_bb, other_bb, join) = (self.new_block(), self.new_block(), self.new_block());
        self.branch(Operand::local(own, MirTy::Bool), own_bb, other_bb);
        for (bb, v) in [(own_bb, Operand::NullPtr), (other_bb, r)] {
            self.cur = Some(bb);
            self.assign(Place::local(was, MirTy::Ptr), Rvalue::Use(v));
            self.terminate(Terminator::Goto(join));
        }
        self.cur = Some(join);
        Ok(Some(was))
    }

    /// A finished task's frame goes back to the root heap it came from (an arena keeps its own),
    /// after the task leaves its group where it has one and ended by returning (`unw` null) or by
    /// an unwind its `with` (`h`) caught, as the interpreter's `base_ended` (R-Device clause 15).
    pub(super) fn emit_task_end(
        &mut self,
        d: &DriveCtx<'p>,
        h: LocalId,
        tf: LocalId,
        is_body: LocalId,
        unw: LocalId,
    ) -> Res<()> {
        let (check, after) = (self.new_block(), self.new_block());
        self.branch(Operand::local(is_body, MirTy::Bool), after, check);
        self.cur = Some(check);
        if let Some(gp) = self.task_group(tf) {
            let gw = self.temp(MirTy::Int, Rvalue::Use(Operand::Place(gp)));
            let (ended, caught, leave, free) = (
                self.new_block(),
                self.new_block(),
                self.new_block(),
                self.new_block(),
            );
            let none = Rvalue::Binary(BinOp::Eq, gw.clone(), Operand::Int(0));
            let none = self.temp(MirTy::Bool, none);
            self.branch(none, free, ended);
            self.cur = Some(ended);
            let ptr = |l| Operand::local(l, MirTy::Ptr);
            let returned = Rvalue::Binary(BinOp::Eq, ptr(unw), Operand::NullPtr);
            let returned = self.temp(MirTy::Bool, returned);
            self.branch(returned, leave, caught);
            self.cur = Some(caught);
            let at_with = self.temp(MirTy::Bool, Rvalue::Binary(BinOp::Eq, ptr(unw), ptr(h)));
            self.branch(at_with, leave, free);
            self.cur = Some(leave);
            let table = self.drive_table(d, h)?;
            self.rt(None, RtFn::GroupLeave, vec![table, gw]);
            self.terminate(Terminator::Goto(free));
            self.cur = Some(free);
        }
        self.free_task_frame(tf);
        self.terminate(Terminator::Goto(after));
        self.cur = Some(after);
        Ok(())
    }

    /// The address of the table of `d`'s handler, whose `with` frame is behind `h`.
    pub(super) fn drive_table(&mut self, d: &DriveCtx<'p>, h: LocalId) -> Res<Operand> {
        let field = (d.hdecl.fields.iter())
            .find(|f| matches!(f.ty, Ty::Slots(..)))
            .ok_or_else(|| "a task-making handler with no `Slots` field".to_string())?;
        let table = self.frame_field_place(h, d.frame, HField::State(&field.name))?;
        Ok(self.addr_of_place(table))
    }

    /// The environment of a frame chunk through the capability at `cap`, reached through
    /// `path`'s hops (a handler frame's capability field).
    pub(super) fn chunk_env(&mut self, cap: &Operand, path: &[frame::Hop]) -> Operand {
        let mut cur = self.temp_local(MirTy::Ptr, Rvalue::Use(cap.clone()));
        for hop in path {
            cur = match hop {
                frame::Hop::Field(s, idx) => {
                    let f = self.struct_ptr_field(cur, *s, *idx);
                    self.temp_local(MirTy::Ptr, Rvalue::Use(Operand::Place(f)))
                }
                frame::Hop::PoolEnv => {
                    let env = self.new_local(MirTy::Ptr);
                    let dst = Place::local(env, MirTy::Ptr);
                    self.rt(
                        Some(dst),
                        RtFn::PoolEnv,
                        vec![Operand::local(cur, MirTy::Ptr)],
                    );
                    env
                }
            };
        }
        Operand::local(cur, MirTy::Ptr)
    }

    /// Task frame `k`'s backing pair (a null function: the root heap).
    pub(super) fn task_backing(&mut self, k: LocalId) -> (Operand, Operand) {
        let b = Operand::Place(Self::task_header(k, mir::TASK_BACKING));
        let e = Operand::Place(Self::task_header(k, mir::TASK_ENV));
        (
            self.temp(MirTy::Ptr, Rvalue::Use(b)),
            self.temp(MirTy::Ptr, Rvalue::Use(e)),
        )
    }

    /// A finished task's frame `k` goes back where it came from.
    pub(super) fn free_task_frame(&mut self, k: LocalId) {
        let pair = self.task_backing(k);
        let size = Rvalue::Use(Operand::Place(Self::task_header(k, mir::TASK_SIZE)));
        self.free_frame(Operand::local(k, MirTy::Ptr), pair, size);
    }

    /// Frame `fp`, of `size` bytes, goes back to the heap, or as a chunk through the backing
    /// pair `(backing, env)` it came from when `backing` is not null.
    pub(super) fn free_frame(
        &mut self,
        fp: Operand,
        (backing, env): (Operand, Operand),
        size: Rvalue,
    ) {
        let (chunk, heap, after) = (self.new_block(), self.new_block(), self.new_block());
        self.branch(backing.clone(), chunk, heap);
        self.cur = Some(chunk);
        let args = [backing, env, fp.clone()]
            .into_iter()
            .chain(frame::chunk_layout());
        self.rt(None, RtFn::FrameChunkFree, args.collect());
        self.terminate(Terminator::Goto(after));
        self.cur = Some(heap);
        let size = self.temp(MirTy::Int, size);
        self.rt(None, RtFn::FrameFree, vec![fp, size]);
        self.terminate(Terminator::Goto(after));
        self.cur = Some(after);
    }
}
