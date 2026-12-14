//! Vector built-ins (systems.md §18.2, design decision 71): a `Simd[n] T` is an LLVM
//! `<n x T>`, and each operation one `Rvalue::Simd`, which `llvm.rs` writes as the vector
//! instruction or intrinsic the scalar operation is per lane. The lane-wise scalar built-ins
//! reach `simd` from their scalar lowerings (`arith.rs`) once an operand is a vector.

use super::*;
use crate::syntax::SimdOp;

/// The panic of a `[p]` load or store whose lanes do not fit its view, the interpreter's.
const VECTOR_OOB: &str = "vector out of bounds";

/// A vector's lane count and lane type.
pub(super) type Shape = (u32, Lane);

/// A lowered vector operand: its value, type and shape.
type VectorArg = (Operand, Ty, Shape);

/// A `Simd` or `Mask` type's lane count and lane type.
pub(super) fn vector_shape(ty: &Ty) -> Option<Shape> {
    match ty {
        Ty::Simd(n, lane) | Ty::Mask(n, lane) => Some((n.known() as u32, *lane)),
        _ => None,
    }
}

impl<'p> FnBuilder<'_, '_, 'p> {
    /// `op` over `args`, whose first vector has `shape`, as a temporary of type `mty`.
    pub(super) fn simd(
        &mut self,
        op: SimdRv,
        (n, lane): Shape,
        args: Vec<Operand>,
        mty: MirTy,
    ) -> Operand {
        self.temp(mty, Rvalue::Simd { op, n, lane, args })
    }

    /// `simd` of a lane-wise operation whose result has the type `ty` of its first vector.
    pub(super) fn simd_lanes(
        &mut self,
        op: SimdRv,
        ty: Ty,
        args: Vec<Operand>,
        span: Span,
    ) -> ExprRes {
        let shape = vector_shape(&ty)
            .ok_or_else(|| outside(format_args!("a vector operation on a `{ty}`"), span))?;
        let mty = self.cx.mir_ty(&ty, span)?;
        let v = self.simd(op, shape, args, mty);
        Ok(Lowered::of(Some(v), ty))
    }

    /// A vector or mask operand, lowered at `hint`: its value, type and shape.
    fn vector_arg(&mut self, e: &'p Expr, hint: Option<&Ty>) -> Res<Option<VectorArg>> {
        let Lowered {
            op: Some(v), ty, ..
        } = self.lower_expr_full(e, hint)?
        else {
            return Ok(None);
        };
        let shape =
            vector_shape(&ty).ok_or_else(|| outside(format_args!("a `{ty}` vector"), e.span))?;
        Ok(Some((v, ty, shape)))
    }

    /// A scalar operand of type `t`, an `Int` literal at `t`'s width.
    fn scalar_arg(&mut self, e: &'p Expr, t: &Ty) -> Res<Option<Operand>> {
        Ok(self.lower_expr(e, Some(t))?.map(|v| coerce_to(t, v)))
    }

    /// A vector built-in with no scalar counterpart.
    pub(super) fn lower_simd_op(
        &mut self,
        op: SimdOp,
        targs: &'p [(Ty, Span)],
        caps: &'p [CapArg],
        args: &'p [Expr],
        span: Span,
    ) -> ExprRes {
        let usize_ty = Ty::Fixed(IntTy::Usize);
        let never = || Ok(Lowered::of(None, Ty::Never));
        match op {
            SimdOp::Splat => {
                let ty = self.subst_ty(&targs[0].0);
                let (_, lane) = vector_shape(&ty)
                    .ok_or_else(|| outside(format_args!("`simd_splat<{ty}>`"), span))?;
                let Some(x) = self.scalar_arg(&args[0], &lane.ty())? else {
                    return never();
                };
                self.simd_lanes(SimdRv::Splat, ty, vec![x], span)
            }
            SimdOp::Lane | SimdOp::WithLane => {
                let Some((v, ty, (_, lane))) = self.vector_arg(&args[0], None)? else {
                    return never();
                };
                let Some(k) = self.scalar_arg(&args[1], &usize_ty)? else {
                    return never();
                };
                if op == SimdOp::WithLane {
                    let Some(x) = self.scalar_arg(&args[2], &lane.ty())? else {
                        return never();
                    };
                    return self.simd_lanes(SimdRv::Insert, ty, vec![v, k, x], span);
                }
                self.simd_scalar(SimdRv::Extract, (&ty, lane.ty()), vec![v, k], span)
            }
            SimdOp::Eq | SimdOp::Lt | SimdOp::Le | SimdOp::Gt | SimdOp::Ge => {
                let Some((a, ty, shape)) = self.vector_arg(&args[0], None)? else {
                    return never();
                };
                let Some((b, _, _)) = self.vector_arg(&args[1], Some(&ty))? else {
                    return never();
                };
                let Ty::Simd(n, lane) = &ty else {
                    return Err(outside(format_args!("`{}` of a `{ty}`", op.name()), span));
                };
                let mask = Ty::Mask(n.clone(), *lane);
                let mty = self.cx.mir_ty(&mask, span)?;
                let m = self.simd(SimdRv::Cmp(op), shape, vec![a, b], mty);
                Ok(Lowered::of(Some(m), mask))
            }
            SimdOp::Select => {
                let Some((m, _, _)) = self.vector_arg(&args[0], None)? else {
                    return never();
                };
                let Some((a, ty, _)) = self.vector_arg(&args[1], None)? else {
                    return never();
                };
                let Some((b, _, _)) = self.vector_arg(&args[2], Some(&ty))? else {
                    return never();
                };
                self.simd_lanes(SimdRv::Select, ty, vec![m, a, b], span)
            }
            SimdOp::Any | SimdOp::All | SimdOp::Bits | SimdOp::First | SimdOp::Count => {
                let Some((m, _, shape)) = self.vector_arg(&args[0], None)? else {
                    return never();
                };
                let query = SimdRv::MaskQuery(op);
                match op {
                    SimdOp::Any | SimdOp::All => {
                        let v = self.simd(query, shape, vec![m], MirTy::Bool);
                        Ok(Lowered::of(Some(v), Ty::Bool))
                    }
                    SimdOp::Bits | SimdOp::Count => {
                        let it = if op == SimdOp::Bits {
                            IntTy::U64
                        } else {
                            IntTy::Usize
                        };
                        let v = self.simd(query, shape, vec![m], MirTy::Fixed(it));
                        Ok(Lowered::of(Some(v), Ty::Fixed(it)))
                    }
                    _ => {
                        let any = SimdRv::MaskQuery(SimdOp::Any);
                        let some = self.simd(any, shape, vec![m.clone()], MirTy::Bool);
                        let some_bb = self.new_block();
                        let none_bb = self.new_block();
                        let (opt, opt_ty) =
                            self.emit_option_val(&usize_ty, some, some_bb, none_bb, |me| {
                                me.simd(query, shape, vec![m], MirTy::Fixed(IntTy::Usize))
                            })?;
                        Ok(Lowered::of(Some(opt), opt_ty))
                    }
                }
            }
            SimdOp::ReduceAdd
            | SimdOp::ReduceMin
            | SimdOp::ReduceMax
            | SimdOp::ReduceAnd
            | SimdOp::ReduceOr
            | SimdOp::ReduceXor => {
                let Some((v, ty, (_, lane))) = self.vector_arg(&args[0], None)? else {
                    return never();
                };
                self.simd_scalar(SimdRv::Reduce(op), (&ty, lane.ty()), vec![v], span)
            }
            SimdOp::Reverse => {
                let Some((v, ty, _)) = self.vector_arg(&args[0], None)? else {
                    return never();
                };
                self.simd_lanes(SimdRv::Reverse, ty, vec![v], span)
            }
            SimdOp::Lookup16 => {
                let Some((v, ty, _)) = self.vector_arg(&args[0], None)? else {
                    return never();
                };
                let Some((t, _, (lanes, _))) = self.vector_arg(&args[1], None)? else {
                    return never();
                };
                self.simd_lanes(SimdRv::Lookup16(lanes), ty, vec![v, t], span)
            }
            SimdOp::Madd | SimdOp::SaturatingMadd => {
                let Some((a, _, shape)) = self.vector_arg(&args[0], None)? else {
                    return never();
                };
                let Some((b, _, _)) = self.vector_arg(&args[1], None)? else {
                    return never();
                };
                let sat = op == SimdOp::SaturatingMadd;
                let wide = if sat { IntTy::I16 } else { IntTy::I32 };
                let to = Ty::Simd(Len::Lit(u64::from(shape.0 / 2)), Lane::Int(wide));
                let mty = self.cx.mir_ty(&to, span)?;
                let r = self.simd(SimdRv::Madd(sat), shape, vec![a, b], mty);
                Ok(Lowered::of(Some(r), to))
            }
            SimdOp::Bitcast => {
                let Some((v, _, shape)) = self.vector_arg(&args[0], None)? else {
                    return never();
                };
                let to = self.subst_ty(&targs[0].0);
                let (n, lane) = vector_shape(&to)
                    .ok_or_else(|| outside(format_args!("`simd_bitcast<{to}>`"), span))?;
                let mty = self.cx.mir_ty(&to, span)?;
                let r = self.simd(SimdRv::Bitcast(n, lane), shape, vec![v], mty);
                Ok(Lowered::of(Some(r), to))
            }
            // A vector load of the array's elements, which lie at their lanes' offsets (a
            // `Bytes[n]`'s bytes at `u8` lanes).
            SimdOp::FromArray => {
                let Lowered {
                    op: Some(a), ty, ..
                } = self.lower_expr_full(&args[0], None)?
                else {
                    return never();
                };
                let shape = match self.subst_ty(&ty) {
                    Ty::Array(n, t) => Lane::of(&t).map(|lane| (n, lane)),
                    Ty::Bytes(Some(n)) => Some((n, Lane::Int(IntTy::U8))),
                    _ => None,
                };
                let Some((n, lane)) = shape else {
                    return Err(outside(format_args!("`simd_from_array` of `{ty}`"), span));
                };
                let arr = self.cx.mir_ty(&ty, span)?;
                let place = match a {
                    Operand::Place(p) => p,
                    a => Place::local(self.temp_local(arr, Rvalue::Use(a)), arr),
                };
                let addr = self.addr_of_place(place);
                self.simd_lanes(SimdRv::Load, Ty::Simd(n, lane), vec![addr], span)
            }
            SimdOp::ToArray => {
                let Some((v, ty, (_, lane))) = self.vector_arg(&args[0], None)? else {
                    return never();
                };
                let Ty::Simd(n, _) = ty else {
                    return Err(outside(format_args!("`simd_to_array` of `{ty}`"), span));
                };
                let array = Ty::Array(n, Box::new(lane.ty()));
                let arr = self.cx.mir_ty(&array, span)?;
                let dst = self.new_local(arr);
                let base = self.addr_of_place(Place::local(dst, arr));
                self.push_stmt(MirStmt::SimdStore { ptr: base, val: v });
                Ok(Lowered::of(Some(Operand::local(dst, arr)), array))
            }
            SimdOp::Load | SimdOp::Store => {
                let cap = caps.first().map(|c| self.resolve_cap_arg(c)).transpose()?;
                let Some(view) = self.lower_expr(&args[0], None)? else {
                    return never();
                };
                let (ptr, len) = self.view_parts(view);
                let Some(i) = self.scalar_arg(&args[1], &usize_ty)? else {
                    return never();
                };
                let stored = match op {
                    SimdOp::Store => match self.vector_arg(&args[2], None)? {
                        Some(v) => Some(v),
                        None => return never(),
                    },
                    _ => None,
                };
                let ty = match &stored {
                    Some((_, ty, _)) => ty.clone(),
                    None => self.subst_ty(&targs[0].0),
                };
                let (n, lane) = vector_shape(&ty)
                    .ok_or_else(|| outside(format_args!("`{}` of a `{ty}`", op.name()), span))?;
                self.note_bounds(cap.is_some(), span);
                if let Some(cap) = &cap {
                    self.vector_bounds(cap, i.clone(), len, n, span)?;
                }
                let elem = self.cx.mir_ty(&lane.ty(), span)?;
                let addr = self.temp(
                    MirTy::Ptr,
                    Rvalue::PtrIndex {
                        ty: elem,
                        ptr,
                        index: i,
                    },
                );
                match stored {
                    Some((v, _, _)) => {
                        self.push_stmt(MirStmt::SimdStore { ptr: addr, val: v });
                        Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
                    }
                    None => self.simd_lanes(SimdRv::Load, ty, vec![addr], span),
                }
            }
        }
    }

    /// `add[p]`, `sub[p]`, `mul[p]`, `shl[p]`, `shr[p]` on two vectors of type `ty`: the panic
    /// through `cap` when some lane traps, with the scalar's message (every lane's is the
    /// same), then the lanes, which wrap no further. A shift by one scalar amount tests the
    /// amount once, as the scalar shift does, and shifts by its splat.
    pub(super) fn lower_simd_panic_arith(
        &mut self,
        op: ArithOp,
        cap: &(CapId, Operand),
        ty: Ty,
        (va, vb): (Operand, Operand),
        span: Span,
    ) -> ExprRes {
        let shape = vector_shape(&ty).ok_or_else(|| outside(format_args!("a `{ty}`"), span))?;
        let (test, lanes, msg) = match op {
            ArithOp::Add | ArithOp::Sub | ArithOp::Mul => {
                let o = match op {
                    ArithOp::Add => OverflowOp::Add,
                    ArithOp::Sub => OverflowOp::Sub,
                    _ => OverflowOp::Mul,
                };
                let ops = vec![va.clone(), vb.clone()];
                (
                    (SimdRv::Overflows(o), ops),
                    SimdRv::Wrap(o),
                    "integer overflow",
                )
            }
            ArithOp::Shl | ArithOp::Shr => {
                let bit = match op {
                    ArithOp::Shl => BitOp::Shl,
                    _ => BitOp::Shr,
                };
                if let (false, Lane::Int(it)) = (matches!(vb.ty(), MirTy::Simd(..)), shape.1) {
                    self.emit_shift_guard(cap, it, vb.clone(), span)?;
                    return self.simd_shift(bit, ty, va, vb, span);
                }
                let ops = vec![vb.clone()];
                (
                    (SimdRv::BadShift, ops),
                    SimdRv::Bit(bit),
                    "shift amount out of range",
                )
            }
            ArithOp::Div | ArithOp::Rem => {
                return Err(outside("division of vectors", span));
            }
        };
        let bad = self.simd(test.0, shape, test.1, MirTy::Bool);
        self.trap_if(cap, bad, Operand::Str(msg.into()), span)?;
        self.simd_lanes(lanes, ty, vec![va, vb], span)
    }

    /// `shl`/`shr` of vector `va` of type `ty` by one scalar amount `k`, checked or proved
    /// in range already: a shift by `k`'s splat, which x86 selects as one `psllw`-family shift
    /// by a scalar count (for byte lanes a word shift and a mask).
    pub(super) fn simd_shift(
        &mut self,
        bit: BitOp,
        ty: Ty,
        va: Operand,
        k: Operand,
        span: Span,
    ) -> ExprRes {
        let shape = vector_shape(&ty).ok_or_else(|| outside(format_args!("a `{ty}`"), span))?;
        let mty = self.cx.mir_ty(&ty, span)?;
        let ks = self.simd(SimdRv::Splat, shape, vec![k], mty);
        self.simd_lanes(SimdRv::Bit(bit), ty, vec![va, ks], span)
    }

    /// A conversion between two vectors of one lane count, lane by lane; `try_from` is `None`
    /// unless every lane converts exactly.
    pub(super) fn lower_simd_convert(
        &mut self,
        conv: Conversion,
        (from, shape): (Ty, Shape),
        (to, lane): (Ty, Lane),
        arg: &'p Expr,
        span: Span,
    ) -> ExprRes {
        let Some(v) = self.lower_expr(arg, Some(&from))? else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let mty = self.cx.mir_ty(&to, span)?;
        let kind = match conv {
            Conversion::Total(kind) => kind,
            Conversion::Checked => {
                let exact = self.simd(SimdRv::Exact(lane), shape, vec![v.clone()], MirTy::Bool);
                // The value `Exact` tests: the lanes truncated, rounded or resized.
                let kind = match (shape.1, lane) {
                    (Lane::Float(_), Lane::Int(_)) => ConvertKind::Sat,
                    (Lane::Int(_), Lane::Float(_)) => ConvertKind::From,
                    _ => ConvertKind::Wrap,
                };
                let val = self.simd(SimdRv::Convert(kind, lane), shape, vec![v], mty);
                let some_bb = self.new_block();
                let none_bb = self.new_block();
                let (opt, opt_ty) = self.emit_option_val(&to, exact, some_bb, none_bb, |_| val)?;
                return Ok(Lowered::of(Some(opt), opt_ty));
            }
        };
        let v = self.simd(SimdRv::Convert(kind, lane), shape, vec![v], mty);
        Ok(Lowered::of(Some(v), to))
    }

    /// `simd` of an operation on a vector of type `vty` whose result is the scalar `ty`.
    fn simd_scalar(
        &mut self,
        op: SimdRv,
        (vty, ty): (&Ty, Ty),
        args: Vec<Operand>,
        span: Span,
    ) -> ExprRes {
        let shape = vector_shape(vty)
            .ok_or_else(|| outside(format_args!("a vector operation on a `{vty}`"), span))?;
        let mty = self.cx.mir_ty(&ty, span)?;
        let v = self.simd(op, shape, args, mty);
        Ok(Lowered::of(Some(v), ty))
    }

    /// A `[p]` load or store's bound: panics through `cap` unless lanes `i .. i + n` lie in a
    /// view of `len` elements, tested as `n <= len` and then `i <= len - n`, which cannot wrap.
    fn vector_bounds(
        &mut self,
        cap: &(CapId, Operand),
        i: Operand,
        len: Operand,
        n: u32,
        span: Span,
    ) -> Res<()> {
        let n = Operand::Fixed(IntTy::Usize, i128::from(n));
        let msg = Operand::Str(VECTOR_OOB.into());
        let short = self.temp(
            MirTy::Bool,
            Rvalue::Binary(BinOp::Lt, len.clone(), n.clone()),
        );
        self.trap_if(cap, short, msg.clone(), span)?;
        let room = self.temp(
            MirTy::Fixed(IntTy::Usize),
            Rvalue::Binary(BinOp::WrapSub, len, n),
        );
        let past = self.temp(MirTy::Bool, Rvalue::Binary(BinOp::Gt, i, room));
        self.trap_if(cap, past, msg, span)
    }
}
