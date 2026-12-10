//! Integer and float arithmetic, conversions and the panic sites that guard them.

use super::*;
use crate::syntax::{SigTy, lane_ty};

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    /// The operands of built-in `b`, typed by its signature (`Spec::sig`), lowered with the
    /// types it gives them, and its `T`: the first `T` operand's type, an `Int` one giving way to
    /// a fixed width, with `Int` literals among the `T` operands coerced to it. A scalar shift
    /// amount of another unsigned type is taken to `T`'s width saturated, so an amount past it
    /// stays outside `0..bits` (decision 9422). `None` when an operand diverges.
    fn lower_by_sig(
        &mut self,
        b: Builtin,
        args: &'p [Expr],
        expected: Option<&Ty>,
    ) -> Res<Option<(Ty, Vec<Operand>)>> {
        let sig = b.spec().sig.expect("a built-in typed by its signature");
        let exp = match (sig.ret, expected.map(|t| self.subst_ty(t))) {
            (SigTy::T, e) => e,
            (SigTy::OptionT, Some(Ty::Named(_, _, mut ts))) if !ts.is_empty() => Some(ts.remove(0)),
            _ => None,
        };
        let exp = exp.filter(|t| sig.admits(t));
        let mut t: Option<Ty> = None;
        let mut ops = Vec::with_capacity(args.len());
        for (p, a) in sig.params.iter().zip(args) {
            let hint = match p {
                SigTy::Bool => Some(Ty::Bool),
                p if p.amount() => t.as_ref().map(lane_ty),
                _ => t.clone().or_else(|| exp.clone()),
            };
            let Lowered {
                op: Some(v), ty, ..
            } = self.lower_expr_full(a, hint.as_ref())?
            else {
                return Ok(None);
            };
            if *p == SigTy::T && matches!(t, None | Some(Ty::Int)) {
                t = Some(ty.clone());
            }
            ops.push((v, ty));
        }
        let t = t.expect("a signature has a `T` operand");
        let mut out = Vec::with_capacity(ops.len());
        for ((v, ty), p) in ops.into_iter().zip(sig.params) {
            out.push(match p {
                SigTy::T => coerce_to(&t, v),
                p if p.amount() => self.shift_amount_at(&lane_ty(&t), v, &ty),
                _ => v,
            });
        }
        Ok(Some((t, out)))
    }

    /// Shift amount `v` of type `kt` at lane type `lt`: a fixed-width amount (unsigned, W-Type)
    /// converted saturating to `lt`, which keeps every value past `lt`'s width past it (at `lt`
    /// itself, the identity); else `v` itself, an `Int` literal at `lt`.
    fn shift_amount_at(&mut self, lt: &Ty, v: Operand, kt: &Ty) -> Operand {
        match kt {
            Ty::Fixed(k) => {
                let (it, mty) = arith_repr(lt);
                let conv = Rvalue::Convert(ConvertKind::Sat, NumTy::Int(*k), NumTy::Int(it), v);
                self.temp(mty, conv)
            }
            _ => coerce_to(lt, v),
        }
    }

    /// `bit_and`, `bit_or`, `bit_xor` and `bit_not` (`a` xor all ones): on the operands' bits,
    /// which never overflow.
    pub(super) fn lower_bitwise(
        &mut self,
        b: Builtin,
        op: BitOp,
        args: &'p [Expr],
        expected: Option<&Ty>,
    ) -> ExprRes {
        let Some((ty, mut ops)) = self.lower_by_sig(b, args, expected)? else {
            return Ok(Lowered::of(None, Ty::Unit));
        };
        let not = b == Builtin::BitNot;
        if let Ty::Simd(..) = ty {
            let rv = if not { SimdRv::Not } else { SimdRv::Bit(op) };
            return self.simd_lanes(rv, ty, ops, args[0].span);
        }
        let (it, mty) = arith_repr(&ty);
        let rhs = if not {
            Operand::Fixed(it, -1)
        } else {
            ops.pop().expect("two operands")
        };
        let dst = self.new_local(mty);
        self.push_stmt(MirStmt::Bitwise {
            op,
            it,
            lhs: ops.pop().expect("an operand"),
            rhs,
            dst: Place::local(dst, mty),
        });
        Ok(Lowered::of(Some(Operand::local(dst, mty)), ty))
    }

    /// `count_ones` and the other `Bits` built-ins, lane by lane on a vector.
    pub(super) fn lower_bits(
        &mut self,
        op: BitsOp,
        args: &'p [Expr],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        let Some((ty, ops)) = self.lower_by_sig(Builtin::Bits(op), args, expected)? else {
            return Ok(Lowered::of(None, Ty::Unit));
        };
        let it = match ty {
            Ty::Fixed(it) => it,
            Ty::Simd(..) => return self.simd_lanes(SimdRv::Bits(op), ty, ops, span),
            _ => return Err(outside(format_args!("`{}` of a `{ty}`", op.name()), span)),
        };
        let mty = MirTy::Fixed(it);
        let dst = self.temp_local(mty, Rvalue::Bits(op, it, ops));
        Ok(Lowered::of(Some(Operand::local(dst, mty)), ty))
    }

    /// `select_unpredictable(c, a, b)`: both operands, then one `select`.
    pub(super) fn lower_select_unpredictable(
        &mut self,
        args: &'p [Expr],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        let b = Builtin::SelectUnpredictable;
        let Some((ty, ops)) = self.lower_by_sig(b, args, expected)? else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let Ok([c, a, b]) = <[Operand; 3]>::try_from(ops) else {
            unreachable!("three operands")
        };
        let mty = self.cx.mir_ty(&ty, span)?;
        let dst = self.temp_local(mty, Rvalue::SelectUnpredictable(c, a, b));
        Ok(Lowered::of(Some(Operand::local(dst, mty)), ty))
    }

    /// `lower_by_sig` of a two-operand built-in.
    fn lower_pair(
        &mut self,
        b: Builtin,
        args: &'p [Expr],
        expected: Option<&Ty>,
    ) -> Res<Option<(Ty, Operand, Operand)>> {
        let Some((ty, ops)) = self.lower_by_sig(b, args, expected)? else {
            return Ok(None);
        };
        let Ok([va, vb]) = <[Operand; 2]>::try_from(ops) else {
            unreachable!("two operands")
        };
        Ok(Some((ty, va, vb)))
    }

    pub(super) fn lower_panic_arith(
        &mut self,
        b: Builtin,
        caps: &'p [CapArg],
        args: &'p [Expr],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        let op = b.arith().expect("an arithmetic built-in");
        let cap = self.resolve_cap_arg(&caps[0])?;
        let Some((ty, va, vb)) = self.lower_pair(b, args, expected)? else {
            return Ok(Lowered::of(None, Ty::Unit));
        };
        if let Ty::Simd(..) = ty {
            return self.lower_simd_panic_arith(op, &cap, ty, (va, vb), span);
        }
        let (it, mty) = arith_repr(&ty);
        let dst = self.new_local(mty);
        if matches!(op, ArithOp::Shl | ArithOp::Shr) {
            self.emit_shift_guard(&cap, it, vb.clone(), span)?;
            let bit = if op == ArithOp::Shl {
                BitOp::Shl
            } else {
                BitOp::Shr
            };
            self.push_stmt(MirStmt::Bitwise {
                op: bit,
                it,
                lhs: va,
                rhs: vb,
                dst: Place::local(dst, mty),
            });
            return Ok(Lowered::of(Some(Operand::local(dst, mty)), ty));
        }
        match overflow_op(op) {
            Some(ovf_op) => {
                let ovf = self.new_local(MirTy::Bool);
                self.push_stmt(MirStmt::OverflowArith {
                    op: ovf_op,
                    it,
                    lhs: va,
                    rhs: vb,
                    val_dst: Place::local(dst, mty),
                    ovf_dst: Place::local(ovf, MirTy::Bool),
                });
                let ovf = Operand::local(ovf, MirTy::Bool);
                self.trap_if(&cap, ovf, Operand::Str("integer overflow".into()), span)?;
            }
            None => {
                let is_rem = op == ArithOp::Rem;
                let is_zero = self.temp(
                    MirTy::Bool,
                    Rvalue::Binary(BinOp::Eq, vb.clone(), Operand::Fixed(it, 0)),
                );
                self.trap_if(&cap, is_zero, Operand::Str("division by zero".into()), span)?;
                if it.signed() {
                    let is_min = self.temp_local(
                        MirTy::Bool,
                        Rvalue::Binary(BinOp::Eq, va.clone(), Operand::Fixed(it, it.min_val())),
                    );
                    let check_neg1_bb = self.new_block();
                    let safe_bb = self.new_block();
                    let ovf_bb = self.new_block();
                    self.branch_cold(Operand::local(is_min, MirTy::Bool), check_neg1_bb, safe_bb);
                    self.cur = Some(check_neg1_bb);
                    let is_neg1 = self.temp_local(
                        MirTy::Bool,
                        Rvalue::Binary(BinOp::Eq, vb.clone(), Operand::Fixed(it, -1)),
                    );
                    self.branch_cold(Operand::local(is_neg1, MirTy::Bool), ovf_bb, safe_bb);
                    self.cur = Some(ovf_bb);
                    self.emit_panic_perform(&cap, Operand::Str("integer overflow".into()), span)?;
                    self.cur = Some(safe_bb);
                }
                self.push_stmt(MirStmt::DivRem {
                    is_rem,
                    it,
                    lhs: va,
                    rhs: vb,
                    dst: Place::local(dst, mty),
                });
            }
        }
        Ok(Lowered::of(Some(Operand::local(dst, mty)), ty))
    }

    /// Proved arithmetic: the checker has shown no overflow or bad divisor, so no check or panic is emitted.
    pub(super) fn lower_proved_arith(
        &mut self,
        b: Builtin,
        args: &'p [Expr],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        let op = b.arith().expect("an arithmetic built-in");
        let Some((ty, va, vb)) = self.lower_pair(b, args, expected)? else {
            return Ok(Lowered::of(None, Ty::Unit));
        };
        // A vector shifted by one amount (R-OverflowFact), the only proved vector form.
        if let Ty::Simd(..) = ty {
            let bit = if op == ArithOp::Shl {
                BitOp::Shl
            } else {
                BitOp::Shr
            };
            return self.simd_shift(bit, ty, va, vb, span);
        }
        let (it, mty) = arith_repr(&ty);
        let dst = self.new_local(mty);
        match op {
            ArithOp::Add | ArithOp::Sub => {
                let op = if op == ArithOp::Add {
                    OverflowOp::Add
                } else {
                    OverflowOp::Sub
                };
                self.assign(Place::local(dst, mty), Rvalue::Proved(op, va, vb));
            }
            ArithOp::Div | ArithOp::Rem => self.push_stmt(MirStmt::DivRem {
                is_rem: op == ArithOp::Rem,
                it,
                lhs: va,
                rhs: vb,
                dst: Place::local(dst, mty),
            }),
            ArithOp::Shl | ArithOp::Shr => self.push_stmt(MirStmt::Bitwise {
                op: if op == ArithOp::Shl {
                    BitOp::Shl
                } else {
                    BitOp::Shr
                },
                it,
                lhs: va,
                rhs: vb,
                dst: Place::local(dst, mty),
            }),
            ArithOp::Mul => return Err(Outside::at("proved multiplication", span)),
        }
        Ok(Lowered::of(Some(Operand::local(dst, mty)), ty))
    }

    pub(super) fn lower_checked_arith(
        &mut self,
        b: Builtin,
        args: &'p [Expr],
        expected: Option<&Ty>,
    ) -> ExprRes {
        let op = b.arith().expect("an arithmetic built-in");
        let Some((ty, va, vb)) = self.lower_pair(b, args, expected)? else {
            return Ok(Lowered::of(None, Ty::Unit));
        };
        if !matches!(ty, Ty::Int | Ty::Fixed(_)) {
            return Err(format!("integer operands required, found `{ty}`").into());
        }
        // `Int` takes the 64-bit signed path, its `Option` payload an `Int`.
        let (it, mty) = arith_repr(&ty);
        let elem_ty = ty;
        match overflow_op(op) {
            Some(ovf_op) => {
                let val_loc = self.new_local(mty);
                let ovf_loc = self.new_local(MirTy::Bool);
                self.push_stmt(MirStmt::OverflowArith {
                    op: ovf_op,
                    it,
                    lhs: va,
                    rhs: vb,
                    val_dst: Place::local(val_loc, mty),
                    ovf_dst: Place::local(ovf_loc, MirTy::Bool),
                });
                let is_ok = self.temp(
                    MirTy::Bool,
                    Rvalue::Binary(
                        BinOp::Eq,
                        Operand::local(ovf_loc, MirTy::Bool),
                        Operand::Bool(false),
                    ),
                );
                let some_bb = self.new_block();
                let none_bb = self.new_block();
                let (opt_op, opt_ty) =
                    self.emit_option_val(&elem_ty, is_ok, some_bb, none_bb, |_| {
                        Operand::local(val_loc, mty)
                    })?;
                Ok(Lowered::of(Some(opt_op), opt_ty))
            }
            None => {
                let is_rem = op == ArithOp::Rem;
                let is_zero = self.temp(
                    MirTy::Bool,
                    Rvalue::Binary(BinOp::Eq, vb.clone(), Operand::Fixed(it, 0)),
                );
                let none_bb = self.new_block();
                let some_bb = self.new_block();
                let is_some = if it.signed() {
                    let nz_bb = self.new_block();
                    let check_neg1_bb = self.new_block();
                    self.branch(is_zero, none_bb, nz_bb);
                    self.cur = Some(nz_bb);
                    let is_min = self.temp(
                        MirTy::Bool,
                        Rvalue::Binary(BinOp::Eq, va.clone(), Operand::Fixed(it, it.min_val())),
                    );
                    self.branch(is_min, check_neg1_bb, some_bb);
                    self.cur = Some(check_neg1_bb);
                    let is_not_neg1 = self.new_local(MirTy::Bool);
                    let is_neg1 = self.temp(
                        MirTy::Bool,
                        Rvalue::Binary(BinOp::Eq, vb.clone(), Operand::Fixed(it, -1)),
                    );
                    self.assign(
                        Place::local(is_not_neg1, MirTy::Bool),
                        Rvalue::Binary(BinOp::Eq, is_neg1, Operand::Bool(false)),
                    );
                    Operand::local(is_not_neg1, MirTy::Bool)
                } else {
                    self.temp(
                        MirTy::Bool,
                        Rvalue::Binary(BinOp::Eq, is_zero, Operand::Bool(false)),
                    )
                };
                let (opt_op, opt_ty) =
                    self.emit_option_val(&elem_ty, is_some, some_bb, none_bb, |me| {
                        let q = me.new_local(mty);
                        me.push_stmt(MirStmt::DivRem {
                            is_rem,
                            it,
                            lhs: va,
                            rhs: vb,
                            dst: Place::local(q, mty),
                        });
                        Operand::local(q, mty)
                    })?;
                Ok(Lowered::of(Some(opt_op), opt_ty))
            }
        }
    }

    pub(super) fn lower_saturating_arith(
        &mut self,
        (b, sop): (Builtin, SaturatingOp),
        args: &'p [Expr],
        expected: Option<&Ty>,
    ) -> ExprRes {
        let Some((ty, va, vb)) = self.lower_pair(b, args, expected)? else {
            return Ok(Lowered::of(None, Ty::Unit));
        };
        let it = match ty {
            Ty::Int => IntTy::I64,
            Ty::Fixed(it) => it,
            Ty::Simd(..) => {
                return self.simd_lanes(SimdRv::Sat(sop), ty, vec![va, vb], args[0].span);
            }
            _ => return Err(format!("integer operands required, found `{ty}`").into()),
        };
        let mty = if ty == Ty::Int {
            MirTy::Int
        } else {
            MirTy::Fixed(it)
        };
        let dst = self.temp_local(mty, Rvalue::SaturatingArith(sop, it, va, vb));
        Ok(Lowered::of(Some(Operand::local(dst, mty)), ty))
    }

    pub(super) fn lower_panic_unwrap(
        &mut self,
        b: Builtin,
        targs: &'p [(Ty, Span)],
        caps: &'p [CapArg],
        args: &'p [Expr],
        span: Span,
    ) -> ExprRes {
        let cap = self.resolve_cap_arg(&caps[0])?;
        let elem_ty = self.subst_ty(&targs[0].0);
        let opt_ty = Ty::Named("Option".into(), None, vec![elem_ty.clone()]);
        let Some(opt_op) = self.lower_expr(&args[0], Some(&opt_ty))? else {
            return Ok(Lowered::of(None, elem_ty));
        };
        let msg_op = if b == Builtin::Expect {
            let Some(m) = self.lower_expr(&args[1], Some(&Ty::Str))? else {
                return Ok(Lowered::of(None, elem_ty));
            };
            m
        } else {
            Operand::Str("called `Option::unwrap()` on a `None` value".into())
        };
        let inst_targs = vec![elem_ty.clone()];
        let (mname, some_layout) = self.cx.prelude_variant("Option", &inst_targs, "Some")?;
        let (_, none_layout) = self.cx.prelude_variant("Option", &inst_targs, "None")?;
        let opt_mty = MirTy::Struct(mname);
        let opt_loc = self.temp_local(opt_mty, Rvalue::Use(opt_op));
        let tag = self.read_tag(Place::local(opt_loc, opt_mty), mname);
        let none = self.cx.layouts[mname].tag_operand(&none_layout);
        let is_none = self.temp(MirTy::Bool, Rvalue::Binary(BinOp::Eq, tag, none));
        self.trap_if(&cap, is_none, msg_op, span)?;
        let (off, fmty) = some_layout.fields[0];
        let pay_place = Place {
            local: opt_loc,
            proj: vec![PlaceElem::EnumPayload(off, fmty)],
            ty: fmty,
        };
        let dst = self.temp_local(fmty, Rvalue::Use(Operand::Place(pay_place)));
        Ok(Lowered::of(Some(Operand::local(dst, fmty)), elem_ty))
    }

    pub(super) fn lower_convert(
        &mut self,
        b: Builtin,
        conv: Conversion,
        targs: &'p [(Ty, Span)],
        args: &'p [Expr],
        span: Span,
    ) -> ExprRes {
        let (from, to) = (self.subst_ty(&targs[0].0), self.subst_ty(&targs[1].0));
        if let (Some(shape), Some((_, lane))) = (vector_shape(&from), vector_shape(&to)) {
            return self.lower_simd_convert(conv, (from, shape), (to, lane), &args[0], span);
        }
        // `Int` lowers as the 64-bit signed type it is (decision 411): the same `i64` the
        // conversion widens and narrows as `I64`.
        let endpoint = |this: &Self, t: &Ty| match this.subst_ty(t) {
            Ty::Int => Some((NumTy::Int(IntTy::I64), MirTy::Int, Ty::Int)),
            Ty::Fixed(it) => Some((NumTy::Int(it), MirTy::Fixed(it), Ty::Fixed(it))),
            Ty::Float(ft) => Some((NumTy::Float(ft), MirTy::Float(ft), Ty::Float(ft))),
            Ty::Char => Some((NumTy::Char, MirTy::Fixed(IntTy::U32), Ty::Char)),
            _ => None,
        };
        let Some((src, _, src_ty)) = endpoint(self, &targs[0].0) else {
            return Err(Outside::at(
                format!("`{b}` source type is not a number type"),
                span,
            ));
        };
        let Some((dst, dst_mty, dst_ty)) = endpoint(self, &targs[1].0) else {
            return Err(Outside::at(
                format!("`{b}` destination type is not a number type"),
                span,
            ));
        };
        let Some(arg_op) = self.lower_expr(&args[0], Some(&src_ty))? else {
            return Ok(Lowered::of(None, dst_ty));
        };
        let arg_op = match src {
            NumTy::Int(it) => coerce_int_op(it, arg_op),
            NumTy::Float(_) | NumTy::Char => arg_op,
        };
        let kind = match conv {
            Conversion::Total(kind) => kind,
            Conversion::Checked => {
                let ok_loc = self.new_local(MirTy::Bool);
                let val_loc = self.new_local(dst_mty);
                self.push_stmt(MirStmt::TryFromCheck {
                    src,
                    dst,
                    arg: arg_op,
                    ok_dst: Place::local(ok_loc, MirTy::Bool),
                    val_dst: Place::local(val_loc, dst_mty),
                });
                let some_bb = self.new_block();
                let none_bb = self.new_block();
                let ok = Operand::local(ok_loc, MirTy::Bool);
                let (opt_op, opt_ty) =
                    self.emit_option_val(&dst_ty, ok, some_bb, none_bb, |_| {
                        Operand::local(val_loc, dst_mty)
                    })?;
                return Ok(Lowered::of(Some(opt_op), opt_ty));
            }
        };
        let dst_loc = self.temp_local(dst_mty, Rvalue::Convert(kind, src, dst, arg_op));
        Ok(Lowered::of(Some(Operand::local(dst_loc, dst_mty)), dst_ty))
    }

    /// A float built-in (systems.md §1.7): of one float type, the type `ffrom_bits` names or
    /// else its operands' (`Spec::sig`); or of one vector of floats, lane by lane.
    pub(super) fn lower_float_op(
        &mut self,
        op: FloatOp,
        targs: &'p [(Ty, Span)],
        args: &'p [Expr],
        expected: Option<&Ty>,
    ) -> ExprRes {
        let never = || Ok(Lowered::of(None, Ty::Never));
        let (ft, ops) = if op == FloatOp::FromBits {
            let ft = match targs.first().map(|(t, s)| (self.subst_ty(t), *s)) {
                Some((Ty::Float(ft), _)) => ft,
                Some((t, s)) => return Err(outside(format_args!("`{}<{t}>`", op.name()), s)),
                None => unreachable!("`ffrom_bits` names its float type"),
            };
            let Some(v) = self.lower_expr(&args[0], Some(&Ty::Fixed(ft.bits_ty())))? else {
                return never();
            };
            (ft, vec![coerce_int_op(ft.bits_ty(), v)])
        } else {
            let Some((ty, ops)) = self.lower_by_sig(Builtin::Float(op), args, expected)? else {
                return never();
            };
            let Ty::Float(ft) = ty else {
                let ty = match (op, ty) {
                    (FloatOp::IsNan, Ty::Simd(n, lane)) => Ty::Mask(n, lane),
                    (_, ty) => ty,
                };
                let shape = vector_shape(&ty).ok_or_else(|| {
                    outside(format_args!("`{}` of `{ty}`", op.name()), args[0].span)
                })?;
                let mty = self.cx.mir_ty(&ty, args[0].span)?;
                let v = self.simd(SimdRv::Float(op), shape, ops, mty);
                return Ok(Lowered::of(Some(v), ty));
            };
            (ft, ops)
        };
        let (mty, ty) = match op {
            FloatOp::IsNan => (MirTy::Bool, Ty::Bool),
            FloatOp::ToBits => (MirTy::Fixed(ft.bits_ty()), Ty::Fixed(ft.bits_ty())),
            _ => (MirTy::Float(ft), Ty::Float(ft)),
        };
        let v = self.temp(mty, Rvalue::Float(op, ft, ops));
        Ok(Lowered::of(Some(v), ty))
    }
}

/// Integer type and MIR type of an arithmetic result: `Int` takes the 64-bit signed path.
fn arith_repr(ty: &Ty) -> (IntTy, MirTy) {
    match ty {
        Ty::Fixed(it) => (*it, MirTy::Fixed(*it)),
        _ => (IntTy::I64, MirTy::Int),
    }
}

/// The overflow-checked operation of `op`; `None` for division and remainder, which check
/// their divisor instead.
fn overflow_op(op: ArithOp) -> Option<OverflowOp> {
    match op {
        ArithOp::Add => Some(OverflowOp::Add),
        ArithOp::Sub => Some(OverflowOp::Sub),
        ArithOp::Mul => Some(OverflowOp::Mul),
        ArithOp::Div | ArithOp::Rem | ArithOp::Shl | ArithOp::Shr => None,
    }
}
