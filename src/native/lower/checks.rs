//! The checks lowering emits over operands: a trap in a cold block, a panic through a `Panic`
//! capability and its root halt, and the coercion of an `Int` literal operand to a fixed width.

use super::*;

/// The panic of a failed index check, static as in the interpreter (`src/interp/bytes.rs`).
pub(super) const OOB: &str = "index out of bounds";
/// The panic of a `gen_get`, `gen_set`, `gen_free` or `*[pa] g` through a stale handle.
pub(super) const STALE_HANDLE: &str = "stale pool handle";

/// The halt of an entailed site's check failing under `WEIR_KEEP_ELIDED=1` (`lower_entailed`):
/// a wrong record, never a program's panic.
const ELIDED: &str = "an entailed check failed";

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    /// `shl[p]`, `shr[p]`: traps unless the shift amount lies in `0..bits` of the operand's type.
    pub(super) fn emit_shift_guard(
        &mut self,
        cap: &(CapId, Operand),
        it: IntTy,
        amount: Operand,
        span: Span,
    ) -> Res<()> {
        let mut bad = vec![(BinOp::Ge, i128::from(it.bits()))];
        if it.signed() {
            bad.push((BinOp::Lt, 0));
        }
        for (cmp, bound) in bad {
            let cond = self.temp(
                MirTy::Bool,
                Rvalue::Binary(cmp, amount.clone(), Operand::Fixed(it, bound)),
            );
            let msg = Operand::Str("shift amount out of range".into());
            self.trap_if(cap, cond, msg, span)?;
        }
        Ok(())
    }

    /// Performs `panic(msg)` through the `Panic` capability `cap`; at an entailed site's own
    /// check under `WEIR_KEEP_ELIDED=1` (`elided`), aborts naming the site instead.
    pub(super) fn emit_panic_perform(
        &mut self,
        (cid, cptr): &(CapId, Operand),
        msg: Operand,
        span: Span,
    ) -> Res<()> {
        if self.elided {
            let at = Operand::Str(self.cx.sources.site(self.at));
            let msg = Operand::Str(ELIDED.into());
            self.terminate(Terminator::Fatal { msg, at });
            return Ok(());
        }
        match cid {
            CapId::Root(_) => {
                let at = self.trap_at(cptr, span);
                self.terminate(Terminator::Fatal { msg, at });
                Ok(())
            }
            CapId::User(inst) => {
                self.invoke_user_op(inst, PANIC_OP, cptr.clone(), vec![msg], span)?;
                Ok(())
            }
            CapId::Opaque(_) | CapId::ArenaAlloc(_) | CapId::PoolAlloc(_) | CapId::ArenaFree(_) => {
                Err("invalid `Panic` capability".to_string().into())
            }
        }
    }

    /// A failed bounds check of `index` against `len`: `panic("index out of bounds")` through
    /// `cap`, whose halt at the root names both (decision 4442), as the interpreter's
    /// `trigger_bounds` does.
    pub(super) fn emit_bounds_panic(
        &mut self,
        cap: &(CapId, Operand),
        (index, len): (Operand, Operand),
        span: Span,
    ) -> Res<()> {
        match cap {
            (CapId::Root(_), cptr) if !self.elided => {
                let at = self.trap_at(cptr, span);
                self.terminate(Terminator::FatalBounds { index, len, at });
                Ok(())
            }
            _ => self.emit_panic_perform(cap, Operand::Str(OOB.into()), span),
        }
    }

    /// `panic_detail`'s `panic(msg)` through `cap`, whose halt at the root reads `msg: <detail>`,
    /// the `len` bytes at `ptr` copied by the runtime (`weir_rt_fatal_detail`), as the
    /// interpreter's `trigger_detail` does.
    pub(super) fn emit_detail_panic(
        &mut self,
        cap: &(CapId, Operand),
        msg: Operand,
        (ptr, len): (Operand, Operand),
        span: Span,
    ) -> Res<()> {
        match cap {
            (CapId::Root(_), cptr) => {
                let at = self.trap_at(cptr, span);
                self.terminate(Terminator::FatalDetail { msg, ptr, len, at });
                Ok(())
            }
            _ => self.emit_panic_perform(cap, msg, span),
        }
    }

    /// `emit_bounds_panic` in a cold block when `index >= len`; lowering continues where not.
    pub(super) fn trap_bounds(
        &mut self,
        cap: &(CapId, Operand),
        (index, len): (Operand, Operand),
        span: Span,
    ) -> Res<()> {
        let bad = self.temp(
            MirTy::Bool,
            Rvalue::Binary(BinOp::Ge, index.clone(), len.clone()),
        );
        let trap_bb = self.new_block();
        let ok_bb = self.new_block();
        self.branch_cold(bad, trap_bb, ok_bb);
        self.cur = Some(trap_bb);
        self.emit_bounds_panic(cap, (index, len), span)?;
        self.cur = Some(ok_bb);
        Ok(())
    }

    /// Panics with `msg` through `cap` in a cold block when `bad` holds; lowering continues where
    /// it does not.
    pub(super) fn trap_if(
        &mut self,
        cap: &(CapId, Operand),
        bad: Operand,
        msg: Operand,
        span: Span,
    ) -> Res<()> {
        let trap_bb = self.new_block();
        let ok_bb = self.new_block();
        self.branch_cold(bad, trap_bb, ok_bb);
        self.cur = Some(trap_bb);
        self.emit_panic_perform(cap, msg, span)?;
        self.cur = Some(ok_bb);
        Ok(())
    }

    /// Panics with `msg` through `cap` in a cold block, after `cold` runs there, unless `ok`
    /// holds; lowering continues where it does.
    pub(super) fn trap_unless(
        &mut self,
        cap: &(CapId, Operand),
        ok: Operand,
        msg: Operand,
        span: Span,
        cold: impl FnOnce(&mut Self),
    ) -> Res<()> {
        let ok_bb = self.new_block();
        let trap_bb = self.new_block();
        self.branch_hint(ok, ok_bb, trap_bb, BranchHint::ElseCold);
        self.cur = Some(trap_bb);
        cold(self);
        self.emit_panic_perform(cap, msg, span)?;
        self.cur = Some(ok_bb);
        Ok(())
    }

    /// `Option<elem_ty>` by `is_some_cond`: `Some` of what `build_some` lowers in `some_bb`, else
    /// `None` in `none_bb`; both join after.
    pub(super) fn emit_option_val(
        &mut self,
        elem_ty: &Ty,
        is_some_cond: Operand,
        some_bb: BlockId,
        none_bb: BlockId,
        build_some: impl FnOnce(&mut Self) -> Operand,
    ) -> Res<(Operand, Ty)> {
        let inst_targs = vec![elem_ty.clone()];
        let (mname, some_layout) = self.cx.prelude_variant("Option", &inst_targs, "Some")?;
        let (_, none_layout) = self.cx.prelude_variant("Option", &inst_targs, "None")?;
        let emty = MirTy::Struct(mname);
        let dst = self.new_local(emty);
        let join_bb = self.new_block();
        self.branch(is_some_cond, some_bb, none_bb);
        self.cur = Some(some_bb);
        let val_op = build_some(self);
        self.write_variant(dst, mname, &some_layout, vec![val_op]);
        self.terminate(Terminator::Goto(join_bb));
        self.cur = Some(none_bb);
        self.write_variant(dst, mname, &none_layout, Vec::new());
        self.terminate(Terminator::Goto(join_bb));
        self.cur = Some(join_bb);
        Ok((
            Operand::local(dst, emty),
            Ty::Named("Option".into(), None, inst_targs),
        ))
    }
}

/// An `Int` literal operand at fixed width `it`; other operands unchanged.
pub(super) fn coerce_int_op(it: IntTy, op: Operand) -> Operand {
    match op {
        Operand::Int(n) => Operand::Fixed(it, it.wrap(n as i128)),
        other => other,
    }
}

/// `coerce_int_op` to `ty` when it is fixed-width.
pub(super) fn coerce_to(ty: &Ty, op: Operand) -> Operand {
    match ty {
        Ty::Fixed(it) => coerce_int_op(*it, op),
        _ => op,
    }
}

/// `coerce_int_op` to `mty` when it is fixed-width.
pub(super) fn coerce_to_mir(mty: &MirTy, op: Operand) -> Operand {
    match mty {
        MirTy::Fixed(it) => coerce_int_op(*it, op),
        _ => op,
    }
}

/// A fixed-width conversion: total (`from`, `wrap`, `sat`) or checked (`try_from`).
#[derive(Clone, Copy)]
pub(super) enum Conversion {
    Total(ConvertKind),
    Checked,
}
