//! The simulated device's ops (R-Device, R-Sys): `slot_submit` queues a device op under a
//! waker's slot, `sys_run` runs one to completion and `sys_try` tries one once. The table ops that
//! complete, count and cancel what is in flight (`slot_reap`, `slot_inflight`, `slot_cancel`) are
//! in `slots.rs`.

use super::*;
use crate::syntax::{DeviceOp, DeviceParam};

impl<'p> FnBuilder<'_, '_, 'p> {
    /// `slot_submit[rx](self.s, w, k, op)` parks `k` under `w`'s slot with `op` in flight; its
    /// completion goes to the continuation at `slot_take` and to its perform site when it is
    /// resumed (`drive_held`), not stored here. With the root's `Loopback` the op goes on the
    /// simulated network whatever the process's device is.
    pub(super) fn lower_slot_submit(
        &mut self,
        caps: &'p [CapArg],
        args: &'p [Expr],
        span: Span,
    ) -> ExprRes {
        let loopback = match caps.first() {
            Some(c) => self.resolve_cap_arg(c)?.0 == CapId::Root(RootEffect::Loopback),
            None => false,
        };
        let Some((op, oargs)) = DeviceOp::of_call(&args[3]) else {
            return Err(outside(
                "`slot_submit` takes a device op as its last operand",
                span,
            ));
        };
        let Some(w) = self.lower_expr(&args[1], None)? else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let ExprKind::Var(kx) = &args[2].kind else {
            return Err(outside("`slot_submit` takes a continuation variable", span));
        };
        let once = match self.lookup_var(kx).map(|vb| &vb.ty) {
            Some(Ty::Cont(_, kind)) => matches!(kind, Kind::Once),
            _ => return Err(outside("`slot_submit` of a non-continuation", span)),
        };
        let Some(k) = self.lower_expr(&args[2], None)? else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let Some([a, b, len, b2, len2, x, y]) = self.device_operands(op, oargs)? else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        // No request reaches a wait a `shield` covers: it takes no A edge.
        let once = if once {
            let (d, h) = self.drive_here("slot_submit", span)?;
            let sh = self.frame_field_place(h, d.frame, HField::Shield)?;
            let asked = self.new_local(MirTy::Int);
            let (covered, open, join) = (self.new_block(), self.new_block(), self.new_block());
            self.branch_cold(Operand::Place(sh), covered, open);
            for (bb, v) in [(covered, 0), (open, 1)] {
                self.cur = Some(bb);
                self.assign(
                    Place::local(asked, MirTy::Int),
                    Rvalue::Use(Operand::Int(v)),
                );
                self.terminate(Terminator::Goto(join));
            }
            self.cur = Some(join);
            Operand::local(asked, MirTy::Int)
        } else {
            Operand::Int(0)
        };
        let code = op.code();
        let (t, _) = self.table_addr(&args[0])?;
        let wa = self.waker_addr(w);
        self.note_shield(&args[2], &k, span)?;
        self.slot_mark(&t, &wa, &k, span)?;
        self.rt(
            None,
            RtFn::SlotSubmit,
            vec![
                t,
                wa,
                k,
                Operand::Int(code),
                a,
                b,
                len,
                b2,
                len2,
                x,
                y,
                once,
                Operand::Int(i64::from(loopback)),
            ],
        );
        Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
    }

    /// A device op's operands in the runtime's shape: the `FdRef`'s address (`a`), each buffer
    /// operand's address and byte length in order (`b`, `len`, then `b2`, `len2`: a path, a second
    /// path or a buffer), the integer operands (`x`, `y`), missing ones filled in; a socket
    /// address is one of them, its `Ip` above its `Port`'s 16 bits (rt_dev.h `weir_dev_addr`).
    /// `None`: an operand diverges. Every lowering of a device op comes here, so this is where
    /// the op's class joins the program's root authority (systems.md §26.2).
    fn device_operands(&mut self, op: DeviceOp, oargs: &'p [Expr]) -> Res<Option<[Operand; 7]>> {
        self.cx.authority.add(op);
        let mut fd = Operand::NullPtr;
        let mut bufs = Vec::new();
        let mut ints = Vec::new();
        let mut ip = Operand::Int(0);
        for (p, e) in op.params().iter().zip(oargs) {
            if matches!(p, DeviceParam::Buf | DeviceParam::BufMut) {
                let Some(buf) = self.bytes_arg(e)? else {
                    return Ok(None);
                };
                bufs.push(buf);
                continue;
            }
            let Some(v) = self.lower_expr(e, None)? else {
                return Ok(None);
            };
            match p {
                DeviceParam::FdRef => fd = v,
                DeviceParam::Fd | DeviceParam::Int | DeviceParam::Off => ints.push(v),
                DeviceParam::Ip => {
                    let hi = self.widen(IntTy::U32, v);
                    let shifted = Rvalue::Binary(BinOp::WrapMul, hi, Operand::Int(1 << 16));
                    ip = self.temp(MirTy::Int, shifted);
                }
                DeviceParam::Port => {
                    let port = self.widen(IntTy::U16, v);
                    let addr = Rvalue::Binary(BinOp::WrapAdd, ip.clone(), port);
                    ints.push(self.temp(MirTy::Int, addr));
                }
                DeviceParam::Buf | DeviceParam::BufMut => unreachable!("buffers lowered above"),
            }
        }
        let none = || (Operand::NullPtr, Operand::Int(0));
        let mut bufs = bufs.into_iter();
        let (b, len) = bufs.next().unwrap_or_else(none);
        let (b2, len2) = bufs.next().unwrap_or_else(none);
        let mut ints = ints.into_iter();
        let x = ints.next().unwrap_or(Operand::Int(0));
        let y = ints.next().unwrap_or(Operand::Int(0));
        Ok(Some([fd, b, len, b2, len2, x, y]))
    }

    /// The unsigned `v` of width `it` as the `Int` the runtime's integer operands are.
    fn widen(&mut self, it: IntTy, v: Operand) -> Operand {
        let (src, dst) = (NumTy::Int(it), NumTy::Int(IntTy::I64));
        let conv = Rvalue::Convert(ConvertKind::From, src, dst, coerce_int_op(it, v));
        self.temp(MirTy::Int, conv)
    }

    /// `sys_run[s](op_*(…))` (R-Sys): the op runs to completion inside the call. Its result is a
    /// local the runtime fills (tag and value; `op_now`'s `Int` alone); a Unit op passes no
    /// result pointer.
    pub(super) fn lower_sys_run(&mut self, args: &'p [Expr], span: Span) -> ExprRes {
        let Some((op, oargs)) = DeviceOp::of_call(&args[0]) else {
            return Err(outside(
                "`sys_run` takes a device op as its only operand",
                span,
            ));
        };
        let Some([a, b, len, b2, len2, x, y]) = self.device_operands(op, oargs)? else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let code = Operand::Int(op.code());
        let ret = op.result();
        if ret == Ty::Unit {
            self.rt(
                None,
                RtFn::SysRun,
                vec![code, a, b, len, b2, len2, x, y, Operand::NullPtr],
            );
            return Ok(Lowered::of(Some(Operand::Unit), Ty::Unit));
        }
        let rm = self.cx.mir_ty(&ret, span)?;
        let dst = self.new_local(rm);
        let out = self.addr_of_place(Place::local(dst, rm));
        self.rt(
            None,
            RtFn::SysRun,
            vec![code, a, b, len, b2, len2, x, y, out],
        );
        Ok(Lowered::of(Some(Operand::local(dst, rm)), ret))
    }

    /// `sys_try[s](op_*(…))` (R-Sys clause 5): the runtime tries the op once and answers whether
    /// it completed, filling the result local (tag, value) when it did; `Some` of it, else `None`.
    pub(super) fn lower_sys_try(&mut self, args: &'p [Expr], span: Span) -> ExprRes {
        let Some((op, oargs)) = DeviceOp::of_call(&args[0]) else {
            return Err(outside(
                "`sys_try` takes a device op as its only operand",
                span,
            ));
        };
        let Some([a, b, len, b2, len2, x, y]) = self.device_operands(op, oargs)? else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let code = Operand::Int(op.code());
        let ret = op.result();
        let rm = self.cx.mir_ty(&ret, span)?;
        let dst = self.new_local(rm);
        let out = self.addr_of_place(Place::local(dst, rm));
        let done = self.rt_value(
            MirTy::Bool,
            RtFn::SysTry,
            vec![code, a, b, len, b2, len2, x, y, out],
        );
        let (some_bb, none_bb) = (self.new_block(), self.new_block());
        let (v, t) =
            self.emit_option_val(&ret, done, some_bb, none_bb, |_| Operand::local(dst, rm))?;
        Ok(Lowered::of(Some(v), t))
    }

    /// `sys_run_in[s](self.t, op_*(…))` (R-Sys clause 7): the runtime runs the op as `sys_run`
    /// does, as an entry of table `t` for the call's duration, and answers whether it completed,
    /// filling the result local (tag, value) when it did; `Some` of it, else `None`: a cancel
    /// request on `t` won.
    pub(super) fn lower_sys_run_in(&mut self, args: &'p [Expr], span: Span) -> ExprRes {
        let Some((op, oargs)) = DeviceOp::of_call(&args[1]) else {
            return Err(outside(
                "`sys_run_in` takes a device op as its last operand",
                span,
            ));
        };
        let Some([a, b, len, b2, len2, x, y]) = self.device_operands(op, oargs)? else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let (t, _) = self.table_addr(&args[0])?;
        let code = Operand::Int(op.code());
        let ret = op.result();
        // The result local the runtime fills (tag, value); a Unit op passes no pointer.
        let res = if ret == Ty::Unit {
            None
        } else {
            let rm = self.cx.mir_ty(&ret, span)?;
            Some((self.new_local(rm), rm))
        };
        let out = match &res {
            Some((dst, rm)) => self.addr_of_place(Place::local(*dst, *rm)),
            None => Operand::NullPtr,
        };
        let done = self.rt_value(
            MirTy::Bool,
            RtFn::SysRunIn,
            vec![t, code, a, b, len, b2, len2, x, y, out],
        );
        let (some_bb, none_bb) = (self.new_block(), self.new_block());
        let (v, t) = self.emit_option_val(&ret, done, some_bb, none_bb, |_| match res {
            Some((dst, rm)) => Operand::local(dst, rm),
            None => Operand::Unit,
        })?;
        Ok(Lowered::of(Some(v), t))
    }
}
