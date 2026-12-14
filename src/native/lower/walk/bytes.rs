//! The byte built-ins (decision 389). A `Bytes[n]` value is an inline `[n x i8]`; a thin
//! `&Bytes[n]` is its address, with the length `n` known statically. An unsized `&Bytes` is a
//! `bytes.view` pair of address and length. A `Str` points at its NUL-terminated data, and its
//! byte length sits in the eight bytes before that data.

use super::*;
use crate::syntax::FloatTy;

/// Panic messages, static as in the interpreter (`src/interp/bytes.rs`).
const SLICE_OOB: &str = "slice out of bounds";
const PUT_OOB: &str = "put does not fit";
const WINDOW_OOB: &str = "window out of bounds";
const COPY_LEN: &str = "copy between views of different lengths";

impl<'p> FnBuilder<'_, '_, 'p> {
    /// `bytes_new(n)`: a zeroed `Bytes[n]` of a literal or `const` length `n`.
    pub(super) fn lower_bytes_new(&mut self, args: &'p [Expr], span: Span) -> ExprRes {
        let len = args[0]
            .kind
            .as_len()
            .ok_or_else(|| outside("a non-literal `bytes` length", span))?;
        let ty = MirTy::Bytes(len.known());
        let t = self.new_local(ty);
        let place = Place::local(t, ty);
        self.assign(place.clone(), Rvalue::ZeroInit(ty));
        Ok(Lowered::of(
            Some(Operand::Place(place)),
            Ty::Bytes(Some(len)),
        ))
    }

    /// The `Panic` a byte op names, or `None` for the proved form, written without one.
    fn panic_cap(&mut self, caps: &'p [CapArg]) -> Res<Option<(CapId, Operand)>> {
        caps.first().map(|c| self.resolve_cap_arg(c)).transpose()
    }

    /// Traps through `cap` when `x op y`; the proved form checks nothing (R-EntryFact: the
    /// checker proved the bound).
    fn bytes_trap(
        &mut self,
        cap: &Option<(CapId, Operand)>,
        op: BinOp,
        (x, y): (Operand, Operand),
        msg: &str,
        span: Span,
    ) -> Res<()> {
        self.note_bounds(cap.is_some(), span);
        let Some(cap) = cap else {
            return Ok(());
        };
        let bad = self.bytes_cmp(op, x, y);
        self.trap_if(cap, bad, Operand::Str(msg.into()), span)
    }

    /// `bytes_trap` for index `i` past the end `len`, whose root halt names both
    /// (`trap_bounds`).
    fn bytes_bounds(
        &mut self,
        cap: &Option<(CapId, Operand)>,
        (i, len): (Operand, Operand),
        span: Span,
    ) -> Res<()> {
        self.note_bounds(cap.is_some(), span);
        match cap {
            Some(cap) => self.trap_bounds(cap, (i, len), span),
            None => Ok(()),
        }
    }

    /// The byte built-ins, dispatched from `lower_builtin`. `caps` holds the panic capability at
    /// the panic sites.
    pub(super) fn lower_bytes_builtin(
        &mut self,
        op: BytesOp,
        caps: &'p [CapArg],
        args: &'p [Expr],
        span: Span,
    ) -> ExprRes {
        let usize_ty = Ty::Fixed(IntTy::Usize);
        let u8_ty = Ty::Fixed(IntTy::U8);
        match op {
            BytesOp::Len => {
                let Some((_, len)) = self.bytes_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                Ok(Lowered::of(Some(len), usize_ty))
            }
            BytesOp::At => {
                let cap = self.panic_cap(caps)?;
                let Some((ptr, len)) = self.bytes_arg(&args[0])? else {
                    return Ok(Lowered::of(None, u8_ty));
                };
                let Some(i) = self.lower_expr(&args[1], Some(&usize_ty))? else {
                    return Ok(Lowered::of(None, u8_ty));
                };
                self.bytes_bounds(&cap, (i.clone(), len), span)?;
                let v = self.bytes_load(ptr, i);
                Ok(Lowered::of(Some(v), u8_ty))
            }
            BytesOp::Set => {
                let cap = self.panic_cap(caps)?;
                let Some((ptr, len)) = self.bytes_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                let Some(i) = self.lower_expr(&args[1], Some(&usize_ty))? else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                let Some(v) = self.lower_expr(&args[2], Some(&u8_ty))? else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                self.bytes_bounds(&cap, (i.clone(), len), span)?;
                let addr = self.bytes_addr(ptr, i);
                self.push_stmt(MirStmt::PtrStore { ptr: addr, val: v });
                Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
            }
            BytesOp::Get => {
                let Some((ptr, len)) = self.bytes_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let Some(i) = self.lower_expr(&args[1], Some(&usize_ty))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let ok = self.bytes_cmp(BinOp::Lt, i.clone(), len);
                let some_bb = self.new_block();
                let none_bb = self.new_block();
                let (op, ty) =
                    self.emit_option_val(&u8_ty, ok, some_bb, none_bb, |me| me.bytes_load(ptr, i))?;
                Ok(Lowered::of(Some(op), ty))
            }
            BytesOp::Put => {
                let Some((ptr, len)) = self.bytes_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let Some(i) = self.lower_expr(&args[1], Some(&usize_ty))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let Some(v) = self.lower_expr(&args[2], Some(&u8_ty))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                // Its answer is the bounds test itself; only the store is conditional.
                let ok = self.bytes_cmp(BinOp::Lt, i.clone(), len);
                let in_bb = self.new_block();
                let join = self.new_block();
                self.branch(ok.clone(), in_bb, join);
                self.cur = Some(in_bb);
                let addr = self.bytes_addr(ptr, i);
                self.push_stmt(MirStmt::PtrStore { ptr: addr, val: v });
                self.terminate(Terminator::Goto(join));
                self.cur = Some(join);
                Ok(Lowered::of(Some(ok), Ty::Bool))
            }
            BytesOp::Slice | BytesOp::SliceMut => {
                let m = Mutability::of(op == BytesOp::SliceMut);
                let cap = self.panic_cap(caps)?;
                let Some((ptr, len)) = self.bytes_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let Some(a) = self.lower_expr(&args[1], Some(&usize_ty))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let Some(e) = self.lower_expr(&args[2], Some(&usize_ty))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                self.bytes_trap(&cap, BinOp::Gt, (a.clone(), e.clone()), SLICE_OOB, span)?;
                self.bytes_trap(&cap, BinOp::Gt, (e.clone(), len), SLICE_OOB, span)?;
                let base = self.bytes_addr(ptr, a.clone());
                let n = self.temp(
                    MirTy::Fixed(IntTy::Usize),
                    Rvalue::Binary(BinOp::WrapSub, e, a),
                );
                let view = self.temp(
                    MirTy::Struct(LayoutId::VIEW),
                    Rvalue::Aggregate(vec![base, n]),
                );
                Ok(Lowered::of(
                    Some(view),
                    Ty::Borrow(m, Box::new(Ty::Bytes(None)), None),
                ))
            }
            BytesOp::StrLen => {
                let Some(s) = self.lower_expr(&args[0], Some(&Ty::Str))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let n = self.str_len_op(s);
                Ok(Lowered::of(Some(n), usize_ty))
            }
            BytesOp::StrBytes => {
                let Some(s) = self.lower_expr(&args[0], Some(&Ty::Str))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let n = self.str_len_op(s.clone());
                Ok(self.shared_view(s, n))
            }
            BytesOp::StrByte => {
                let cap = self.panic_cap(caps)?;
                let Some(s) = self.lower_expr(&args[0], Some(&Ty::Str))? else {
                    return Ok(Lowered::of(None, u8_ty));
                };
                let Some(i) = self.lower_expr(&args[1], Some(&usize_ty))? else {
                    return Ok(Lowered::of(None, u8_ty));
                };
                let len = self.str_len_op(s.clone());
                self.bytes_bounds(&cap, (i.clone(), len), span)?;
                let v = self.bytes_load(s, i);
                Ok(Lowered::of(Some(v), u8_ty))
            }
            BytesOp::PutStr | BytesOp::PutBytes => {
                let cap = self.resolve_cap_arg(&caps[0])?;
                let Some((dptr, dlen)) = self.bytes_arg(&args[0])? else {
                    return Ok(Lowered::of(None, usize_ty));
                };
                let Some(at) = self.lower_expr(&args[1], Some(&usize_ty))? else {
                    return Ok(Lowered::of(None, usize_ty));
                };
                let (src, n) = if op == BytesOp::PutStr {
                    let Some(s) = self.lower_expr(&args[2], Some(&Ty::Str))? else {
                        return Ok(Lowered::of(None, usize_ty));
                    };
                    let n = self.str_len_op(s.clone());
                    (s, n)
                } else {
                    let Some((sptr, slen)) = self.bytes_arg(&args[2])? else {
                        return Ok(Lowered::of(None, usize_ty));
                    };
                    (sptr, slen)
                };
                self.note_bounds(true, span);
                let bad = self.bytes_cmp(BinOp::Gt, at.clone(), dlen.clone());
                self.trap_if(&cap, bad, Operand::Str(PUT_OOB.into()), span)?;
                let room = self.temp(
                    MirTy::Fixed(IntTy::Usize),
                    Rvalue::Binary(BinOp::WrapSub, dlen, at.clone()),
                );
                let bad = self.bytes_cmp(BinOp::Gt, n.clone(), room);
                self.trap_if(&cap, bad, Operand::Str(PUT_OOB.into()), span)?;
                let dst = self.bytes_addr(dptr, at.clone());
                self.push_stmt(MirStmt::MemMove {
                    dst,
                    src,
                    len: n.clone(),
                    elem: None,
                    disjoint: false,
                });
                let total = self.temp(
                    MirTy::Fixed(IntTy::Usize),
                    Rvalue::Binary(BinOp::WrapAdd, at, n),
                );
                Ok(Lowered::of(Some(total), usize_ty))
            }
            // One `memmove` of `src` over `dst`, after the `[p]` form's length test.
            BytesOp::Copy => {
                let cap = self.panic_cap(caps)?;
                let Some((dptr, dlen)) = self.bytes_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                let Some((sptr, slen)) = self.bytes_arg(&args[1])? else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                self.bytes_trap(
                    &cap,
                    BinOp::Lt,
                    (slen.clone(), dlen.clone()),
                    COPY_LEN,
                    span,
                )?;
                self.bytes_trap(&cap, BinOp::Gt, (slen.clone(), dlen), COPY_LEN, span)?;
                self.push_stmt(MirStmt::MemMove {
                    dst: dptr,
                    src: sptr,
                    len: slen,
                    elem: None,
                    disjoint: false,
                });
                Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
            }
            BytesOp::AlignOffset => {
                let Some((ptr, _)) = self.bytes_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let Some(n) = self.lower_expr(&args[1], Some(&usize_ty))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let pad = self.temp(MirTy::Fixed(IntTy::Usize), Rvalue::PtrAlignOffset(ptr, n));
                Ok(Lowered::of(Some(pad), usize_ty))
            }
            // The `&Fd` operand is the descriptor's address, as a device op's (`FdRef`).
            BytesOp::MapBytes => {
                let Some(f) = self.lower_expr(&args[0], None)? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let len_ty = MirTy::Fixed(IntTy::Usize);
                let n = self.new_local(len_ty);
                let out = self.addr_of_place(Place::local(n, len_ty));
                let p = self.rt_value(MirTy::Ptr, RtFn::MapBytes, vec![f, out]);
                Ok(self.shared_view(p, Operand::local(n, len_ty)))
            }
        }
    }

    /// `load_be<T>[p](b, at)` and the other word built-ins: one `size_of(T)`-byte load or store
    /// at `at` (`PtrLoad` and `PtrStore` are `align 1`), through `llvm.bswap` when the window's
    /// byte order is not the target's. A `[p]` form first traps unless `at <= len` and
    /// `size_of(T) <= len - at`, neither of which overflows; the proved form checks nothing.
    pub(super) fn lower_word_builtin(
        &mut self,
        op: WordOp,
        targs: &'p [(Ty, Span)],
        caps: &'p [CapArg],
        args: &'p [Expr],
        span: Span,
    ) -> ExprRes {
        let usize_ty = Ty::Fixed(IntTy::Usize);
        let named = targs.first().map(|(t, _)| self.subst_ty(t));
        let cap = self.panic_cap(caps)?;
        let (ptr, len) = if op.on_str() {
            let Some(s) = self.lower_expr(&args[0], Some(&Ty::Str))? else {
                return Ok(Lowered::of(None, Ty::Never));
            };
            let len = self.str_len_op(s.clone());
            (s, len)
        } else {
            let Some(view) = self.bytes_arg(&args[0])? else {
                return Ok(Lowered::of(None, Ty::Never));
            };
            view
        };
        let Some(at) = self.lower_expr(&args[1], Some(&usize_ty))? else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let (stored, ty) = if op.stores() {
            let Lowered {
                op: Some(v), ty, ..
            } = self.lower_expr_full(&args[2], named.as_ref())?
            else {
                return Ok(Lowered::of(None, Ty::Never));
            };
            (Some(v), named.unwrap_or(ty))
        } else {
            let ty =
                named.ok_or_else(|| outside(format_args!("`{}` without `T`", op.name()), span))?;
            (None, ty)
        };
        // A scalar is one lane; a vector `Simd[n] τ` is `n` lanes of `τ` in a row.
        let (lane, count) = match &ty {
            Ty::Fixed(it) => (Lane::Int(*it), None),
            Ty::Simd(n, lane) => (*lane, Some(n.known() as u32)),
            _ => return Err(outside(format_args!("`{}` of a `{ty}`", op.name()), span)),
        };
        self.note_bounds(cap.is_some(), span);
        if let Some(cap) = &cap {
            let bad = self.bytes_cmp(BinOp::Gt, at.clone(), len.clone());
            self.trap_if(cap, bad, Operand::Str(WINDOW_OOB.into()), span)?;
            let room = self.temp(
                MirTy::Fixed(IntTy::Usize),
                Rvalue::Binary(BinOp::WrapSub, len, at.clone()),
            );
            let size = lane.bytes() * u64::from(count.unwrap_or(1));
            let n = Operand::Fixed(IntTy::Usize, i128::from(size));
            let bad = self.bytes_cmp(BinOp::Gt, n, room);
            self.trap_if(cap, bad, Operand::Str(WINDOW_OOB.into()), span)?;
        }
        let addr = self.bytes_addr(ptr, at);
        // `weir build` targets its own host (`native::flags`), so the build's byte order is the
        // target's; one byte has no order. A float lane moves as its bits.
        let swap = lane.bytes() > 1 && op.big() != cfg!(target_endian = "big");
        let it = match lane {
            Lane::Int(it) => it,
            Lane::Float(FloatTy::F32) => IntTy::U32,
            Lane::Float(FloatTy::F64) => IntTy::U64,
        };
        let (mty, vty) = match count {
            None => (MirTy::Fixed(it), MirTy::Fixed(it)),
            Some(n) => (MirTy::Simd(n, Lane::Int(it)), MirTy::Simd(n, lane)),
        };
        // Vector operation `op` on `w`, of lanes `from`, to a value of type `to`.
        let simd = |me: &mut Self, w: Operand, op: SimdRv, from: Lane, to: MirTy| {
            let n = count.expect("a float lane is a vector's");
            let args = vec![w];
            me.temp(
                to,
                Rvalue::Simd {
                    op,
                    n,
                    lane: from,
                    args,
                },
            )
        };
        let swapped = |me: &mut Self, w: Operand| match (swap, count) {
            (false, _) => w,
            (true, None) => me.temp(mty, Rvalue::Bits(BitsOp::SwapBytes, it, vec![w])),
            (true, Some(_)) => {
                let op = SimdRv::Bits(BitsOp::SwapBytes);
                simd(me, w, op, Lane::Int(it), mty)
            }
        };
        let float = matches!(lane, Lane::Float(_));
        match stored {
            Some(v) => {
                let v = if float {
                    simd(self, v, SimdRv::Float(FloatOp::ToBits), lane, mty)
                } else {
                    v
                };
                let val = swapped(self, v);
                self.push_stmt(MirStmt::PtrStore { ptr: addr, val });
                Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
            }
            None => {
                let w = self.temp(mty, Rvalue::PtrLoad(mty, addr));
                let w = swapped(self, w);
                let w = if float {
                    simd(self, w, SimdRv::Float(FloatOp::FromBits), lane, vty)
                } else {
                    w
                };
                Ok(Lowered::of(Some(w), ty))
            }
        }
    }

    /// The address and byte length of a `&Bytes` argument, lowered without an expected type so a
    /// thin `&Bytes[n]` and an unsized `&Bytes` are both accepted.
    pub(super) fn bytes_arg(&mut self, e: &'p Expr) -> Res<Option<(Operand, Operand)>> {
        let Lowered { op, ty, .. } = self.lower_expr_full(e, None)?;
        let Some(op) = op else {
            return Ok(None);
        };
        match ty {
            Ty::Borrow(_, inner, _) => match *inner {
                Ty::Bytes(Some(n)) => Ok(Some((
                    op,
                    Operand::Fixed(IntTy::Usize, i128::from(n.known())),
                ))),
                Ty::Bytes(None) => Ok(Some(self.view_parts(op))),
                other => Err(outside(format_args!("a `&{other}` byte argument"), e.span)),
            },
            other => Err(outside(format_args!("a `{other}` byte argument"), e.span)),
        }
    }

    /// Lowers an argument expected at `exp`, unsizing a thin `&Bytes[n]` to a `&Bytes` view.
    pub(super) fn lower_arg(&mut self, e: &'p Expr, exp: &Ty) -> Res<Option<Operand>> {
        let Lowered { op, ty: aty, .. } = self.lower_expr_full(e, Some(exp))?;
        Ok(op.map(|op| self.coerce_bytes_view(op, &aty, exp)))
    }

    /// `a op b` on two `usize` operands, as a `Bool` temporary.
    fn bytes_cmp(&mut self, op: BinOp, a: Operand, b: Operand) -> Operand {
        self.temp(MirTy::Bool, Rvalue::Binary(op, a, b))
    }

    /// The address of byte `i` from `ptr`.
    fn bytes_addr(&mut self, ptr: Operand, i: Operand) -> Operand {
        self.temp(MirTy::Ptr, Rvalue::PtrAdd(ptr, i))
    }

    /// The byte at `i` from `ptr`, with no bounds check.
    fn bytes_load(&mut self, ptr: Operand, i: Operand) -> Operand {
        let addr = self.bytes_addr(ptr, i);
        self.temp(
            MirTy::Fixed(IntTy::U8),
            Rvalue::PtrLoad(MirTy::Fixed(IntTy::U8), addr),
        )
    }
}
