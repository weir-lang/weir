//! Inline arrays (R-Array): `[e1, …, en]`, `array_repeat`, the element built-ins, the `Slice`
//! views and an array's destruction. An `Array[n] T` is an array row (`Layouts::array`), an
//! `Array[n] u8` a `MirTy::Bytes` (`mir_ty`), both always in memory (`Pass::Mem`); element `i`
//! is reached through its address, `PtrIndex` from the array's, so no whole array is loaded and
//! the index may be dynamic.

use super::*;

impl<'p> FnBuilder<'_, '_, 'p> {
    /// `[e1, …, en]`: each operand evaluated in order, then moved into its element. The element
    /// type is the expected array's, else the first operand's that is not `!`; an expected type
    /// naming `home` gives it up to its regions, which are the first operand's (as the checker
    /// types it).
    pub(super) fn lower_array_lit(
        &mut self,
        elems: &'p [Expr],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        let written = match expected {
            Some(Ty::Array(_, t)) => Some(&**t),
            _ => None,
        };
        let mut regs = Vec::new();
        written.into_iter().for_each(|t| t.regions(&mut regs));
        let open = regs.iter().any(|r| r == crate::syntax::HOME);
        let mut elem_ty = written.map(|t| self.subst_ty(t));
        let mut fixed = false;
        let mut ops = Vec::with_capacity(elems.len());
        self.hold_operands();
        for x in elems {
            // An open `home` stays open in the expected type of the operand that fixes it: a
            // glue's own `home` is another region.
            let hint = if open && !fixed {
                written
            } else {
                elem_ty.as_ref()
            };
            let Lowered {
                op: Some(op),
                ty: xty,
                ..
            } = self.lower_expr_full(x, hint)?
            else {
                self.take_operands();
                return Ok(Lowered::of(None, Ty::Never));
            };
            self.hold_operand(&op, &xty);
            if !fixed && xty != Ty::Never {
                fixed = true;
                let same = |t: &Ty| open && t.erase_regions() == xty.erase_regions();
                if elem_ty.as_ref().is_none_or(same) {
                    elem_ty = Some(xty);
                }
            }
            ops.push(op);
        }
        self.take_operands();
        let elem_ty = elem_ty.ok_or_else(|| outside("an array literal of `!` elements", span))?;
        let elem = self.cx.mir_ty(&elem_ty, span)?;
        let n = elems.len() as u64;
        let ty = Ty::Array(Len::Lit(n), Box::new(elem_ty.clone()));
        let arr = self.cx.mir_ty(&ty, span)?;
        let dst = self.new_local(arr);
        let base = self.addr_of_place(Place::local(dst, arr));
        for (k, op) in (0..n).zip(ops) {
            let at = self.array_elem(elem, base.clone(), usize_op(k));
            self.assign(at, Rvalue::Use(coerce_to(&elem_ty, op)));
        }
        Ok(Lowered::of(Some(Operand::local(dst, arr)), ty))
    }

    /// The array built-ins, dispatched from `lower_builtin`; `caps` holds the `Panic` of a `[p]`
    /// element built-in.
    pub(super) fn lower_array_builtin(
        &mut self,
        op: ArrayOp,
        caps: &'p [CapArg],
        args: &'p [Expr],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        match op {
            ArrayOp::Empty => unreachable!("`lower_builtin` makes an empty array"),
            ArrayOp::Repeat => self.lower_array_repeat(args, expected, span),
            ArrayOp::View | ArrayOp::ViewMut => {
                let Some((a, n, elem_ty)) = self.array_operand(&args[0], span)? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                // A view is its first element's address and the length, as a `Buf`'s is.
                let view = MirTy::Struct(LayoutId::VIEW);
                let v = self.temp(view, Rvalue::Aggregate(vec![a, usize_op(n)]));
                let slice = Ty::Slice(Box::new(elem_ty));
                let m = Mutability::of(op.writes());
                Ok(Lowered::of(Some(v), Ty::Borrow(m, Box::new(slice), None)))
            }
            ArrayOp::Get | ArrayOp::Replace | ArrayOp::Ref | ArrayOp::Mut => {
                self.lower_array_elem(op, caps, args, span)
            }
        }
    }

    /// The type `array_empty<T>()` makes.
    pub(super) fn empty_array(&self, targs: &[(Ty, Span)], span: Span) -> Res<Ty> {
        let (t, _) = (targs.first()).ok_or_else(|| outside("`array_empty` of no type", span))?;
        Ok(Ty::Array(Len::Lit(0), Box::new(self.subst_ty(t))))
    }

    /// `array_repeat(x, n)`: `x`, a `copy` value, stored into each of the `n` elements in a
    /// loop (`n` may be 0); `n` is a literal or `const` operand, evaluated as one too.
    fn lower_array_repeat(
        &mut self,
        args: &'p [Expr],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        let exp_elem = match expected.map(|t| self.subst_ty(t)) {
            Some(Ty::Array(_, t)) => Some(*t),
            _ => None,
        };
        let Lowered {
            op: Some(x),
            ty: xty,
            ..
        } = self.lower_expr_full(&args[0], exp_elem.as_ref())?
        else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let len = (args[1].kind.as_len())
            .ok_or_else(|| outside("a non-literal `array_repeat` length", span))?;
        if self
            .lower_expr(&args[1], Some(&Ty::Fixed(IntTy::Usize)))?
            .is_none()
        {
            return Ok(Lowered::of(None, Ty::Never));
        }
        let elem_ty = exp_elem.unwrap_or(xty);
        let x = coerce_to(&elem_ty, x);
        let elem = self.cx.mir_ty(&elem_ty, span)?;
        let n = len.known();
        let ty = Ty::Array(len, Box::new(elem_ty));
        let arr = self.cx.mir_ty(&ty, span)?;
        let dst = self.new_local(arr);
        // Preserve a single memset for zero-filled buffers even when LLVM's loop passes are off.
        if matches!(
            x,
            Operand::Fixed(_, 0) | Operand::Int(0) | Operand::Bool(false)
        ) {
            self.assign(Place::local(dst, arr), Rvalue::ZeroInit(arr));
            return Ok(Lowered::of(Some(Operand::local(dst, arr)), ty));
        }
        let base = self.addr_of_place(Place::local(dst, arr));
        // A held copy, so every element gets the value `x` had here.
        let x = match x {
            Operand::Place(p) => self.temp(elem, Rvalue::Use(Operand::Place(p))),
            x => x,
        };
        self.array_loop(n, |me, i| {
            let at = me.array_elem(elem, base.clone(), i);
            me.assign(at, Rvalue::Use(x.clone()));
            Ok(())
        })?;
        Ok(Lowered::of(Some(Operand::local(dst, arr)), ty))
    }

    /// `array_get`, `array_replace`, `array_ref` and `array_mut` on element `i` of the array
    /// `args[0]` borrows. A `[p]` form first panics `"index out of bounds"` through `p` unless
    /// `i < n`, as the checked byte built-ins do; the proved form checks nothing (R-EntryFact:
    /// the checker proved `i < n`).
    fn lower_array_elem(
        &mut self,
        op: ArrayOp,
        caps: &'p [CapArg],
        args: &'p [Expr],
        span: Span,
    ) -> ExprRes {
        let cap = caps.first().map(|c| self.resolve_cap_arg(c)).transpose()?;
        let Some((a, n, elem_ty)) = self.array_operand(&args[0], span)? else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let Some(i) = self.lower_expr(&args[1], Some(&Ty::Fixed(IntTy::Usize)))? else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let x = if op == ArrayOp::Replace {
            match self.lower_expr(&args[2], Some(&elem_ty))? {
                Some(x) => Some(coerce_to(&elem_ty, x)),
                None => return Ok(Lowered::of(None, Ty::Never)),
            }
        } else {
            None
        };
        // Read now: a later write of `i`'s variable must not move the checked index.
        let i = self.temp(USIZE, Rvalue::Use(coerce_to(&Ty::Fixed(IntTy::Usize), i)));
        self.note_bounds(cap.is_some(), span);
        if let Some(cap) = &cap {
            self.trap_bounds(cap, (i.clone(), usize_op(n)), span)?;
        }
        let elem = self.cx.mir_ty(&elem_ty, span)?;
        let at = self.array_elem(elem, a, i);
        match op {
            ArrayOp::Get => {
                let v = self.temp(elem, Rvalue::Use(Operand::Place(at)));
                Ok(Lowered::of(Some(v), elem_ty))
            }
            // The old element moves out to the caller, which owns it; no glue runs on it.
            ArrayOp::Replace => {
                let old = self.temp(elem, Rvalue::Use(Operand::Place(at.clone())));
                self.assign(at, Rvalue::Use(x.expect("lowered above")));
                Ok(Lowered::of(Some(old), elem_ty))
            }
            _ => {
                let m = Mutability::of(op.writes());
                let ptr = Operand::local(at.local, MirTy::Ptr);
                Ok(Lowered::of(
                    Some(ptr),
                    Ty::Borrow(m, Box::new(elem_ty), None),
                ))
            }
        }
    }

    /// The address, length and element type of the array a built-in's first argument borrows
    /// (`&a`, `&mut a`, or a local holding such a borrow).
    fn array_operand(&mut self, e: &'p Expr, span: Span) -> Res<Option<(Operand, u64, Ty)>> {
        let Lowered { op, ty, .. } = self.lower_expr_full(e, None)?;
        let Some(op) = op else {
            return Ok(None);
        };
        match self.subst_ty(&ty) {
            Ty::Borrow(_, inner, _) => match *inner {
                Ty::Array(n, t) => Ok(Some((op, n.known(), *t))),
                other => Err(outside(
                    format_args!("an array built-in on `&{other}`"),
                    span,
                )),
            },
            other => Err(outside(
                format_args!("an array built-in on `{other}`"),
                span,
            )),
        }
    }
}
