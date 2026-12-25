//! The raw pointer built-ins (WP3.3). A `Ptr[r, T]` addresses `T` slots in region `r` (the heap,
//! or an arena); `ptr_offset` steps in units of LLVM's alloc size of `T` bytes, so element
//! addresses and sizes come from LLVM's own layout. The checker (`check/raw.rs`) has validated
//! each form, so lowering trusts the argument types.

use super::*;
use crate::syntax::RawOp;

/// The alignment `alloc_raw`, `resize_raw` or `realloc_raw` asks for, from its slots'
/// alignment `align` and its alignment operand `a`, a literal or `const` (W-Align clause 5):
/// the larger of the two.
fn raw_align(a: Option<&Expr>, align: usize, span: Span) -> Res<usize> {
    let Some(a) = a else {
        return Ok(align);
    };
    let n = a
        .kind
        .as_len()
        .ok_or_else(|| outside("a non-literal alignment", span))?;
    Ok(align.max(usize::try_from(n.known()).unwrap_or(usize::MAX)))
}

impl<'p> FnBuilder<'_, '_, 'p> {
    /// `replace(p, v)`: loads the old value of `*p`, stores `v` there, and yields the old value.
    pub(super) fn lower_replace(&mut self, args: &'p [Expr], span: Span) -> ExprRes {
        let Lowered {
            op: Some(p),
            ty: pty,
            ..
        } = self.lower_expr_full(&args[0], None)?
        else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let Ty::Borrow(Mutability::Mut, pointee, _) = &pty else {
            return Err("`replace` takes a `&mut` borrow".to_string().into());
        };
        let pointee = (**pointee).clone();
        let mt = self.cx.mir_ty(&pointee, span)?;
        let Some(v) = self.lower_expr(&args[1], Some(&pointee))? else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let old = self.raw_load(p.clone(), &mt);
        self.push_stmt(MirStmt::PtrStore { ptr: p, val: v });
        Ok(Lowered::of(Some(Operand::local(old, mt)), pointee))
    }

    /// `swap(a, b)`: both pointees loaded, then each stored through the other pointer.
    pub(super) fn lower_swap(&mut self, args: &'p [Expr], span: Span) -> ExprRes {
        let Lowered {
            op: Some(a),
            ty: aty,
            ..
        } = self.lower_expr_full(&args[0], None)?
        else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let Ty::Borrow(Mutability::Mut, pointee, _) = &aty else {
            return Err("`swap` takes `&mut` borrows".to_string().into());
        };
        let Some(b) = self.lower_expr(&args[1], Some(&aty))? else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let mt = self.cx.mir_ty(pointee, span)?;
        let va = self.raw_load(a.clone(), &mt);
        let vb = self.raw_load(b.clone(), &mt);
        self.push_stmt(MirStmt::PtrStore {
            ptr: a,
            val: Operand::local(vb, mt),
        });
        self.push_stmt(MirStmt::PtrStore {
            ptr: b,
            val: Operand::local(va, mt),
        });
        Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
    }

    /// The raw pointer built-ins, dispatched from `lower_builtin`.
    pub(super) fn lower_raw_builtin(
        &mut self,
        op: RawOp,
        targs: &'p [(Ty, Span)],
        caps: &'p [CapArg],
        args: &'p [Expr],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        match op {
            // `resize_raw[a](p, n, m)`: `a.resize(p, l, m · size(T))` on `alloc_raw`'s block of
            // `n` slots, `l` its layout, aligned as the block was (W-Align clause 5).
            RawOp::ResizeRaw => {
                let (cid, cptr) = self.resolve_cap_arg(&caps[0])?;
                let Some((p, t, _)) = self.raw_ptr_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let mt = self.cx.mir_ty(&t, span)?;
                let usize_ty = Ty::Fixed(IntTy::Usize);
                let Some(n) = self.lower_expr(&args[1], Some(&usize_ty))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let Some(m) = self.lower_expr(&args[2], Some(&usize_ty))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let align = raw_align(args.get(3), self.value_layout(&t, &mt).1, span)?;
                let size = self.raw_scale(n, &mt);
                let to = self.raw_scale(m, &mt);
                let align = Operand::Fixed(IntTy::Usize, align as i128);
                let ok = self.emit_resize_raw(&cid, cptr, (p, size), (to, align), span)?;
                Ok(Lowered::of(ok, Ty::Bool))
            }
            // `realloc_raw[a](p, n, m)`: the allocation at the address returned (decision 1241).
            RawOp::ReallocRaw => {
                let (cid, cptr) = self.resolve_cap_arg(&caps[0])?;
                let Some((p, t, pty)) = self.raw_ptr_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let mt = self.cx.mir_ty(&t, span)?;
                let usize_ty = Ty::Fixed(IntTy::Usize);
                let Some(n) = self.lower_expr(&args[1], Some(&usize_ty))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let Some(m) = self.lower_expr(&args[2], Some(&usize_ty))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let align = raw_align(args.get(3), self.value_layout(&t, &mt).1, span)?;
                let size = self.raw_scale(n, &mt);
                let to = self.raw_scale(m, &mt);
                let q = self.emit_realloc_raw(&cid, cptr, (p, size), (to, align), span)?;
                Ok(Lowered::of(q, pty))
            }
            RawOp::BytesStorage => self.lower_bytes_storage(args),
            RawOp::PtrAlignOffset => self.lower_ptr_align_offset(args),
            RawOp::PtrNull => {
                let t = self.subst_ty(&targs[0].0);
                let r = match expected {
                    Some(Ty::Ptr(r, _)) => r.clone(),
                    _ => crate::syntax::AMBIENT.to_string(),
                };
                Ok(Lowered::of(Some(Operand::NullPtr), Ty::Ptr(r, Box::new(t))))
            }
            RawOp::PtrFromAddr => {
                let t = self.subst_ty(&targs[0].0);
                let usize_ty = Ty::Fixed(IntTy::Usize);
                let Some(a) = self.lower_expr(&args[0], Some(&usize_ty))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let pty = Ty::Ptr(crate::syntax::FOREIGN_REGION.into(), Box::new(t));
                let rv = Rvalue::PtrFromAddr(a);
                Ok(Lowered::of(Some(self.temp(MirTy::Ptr, rv)), pty))
            }
            RawOp::FnAddr => {
                let ExprKind::Str(sym) = &args[0].kind else {
                    return Err(Outside::at("`fn_addr` of no symbol", span));
                };
                // One no call reaches is declared all the same.
                let externs = &self.cx.idx.program().externs;
                if let Some(x) = externs.iter().find(|x| x.symbol() == Some(&**sym)) {
                    self.cx.instantiate_extern(x)?;
                }
                let u8s = Box::new(Ty::Fixed(IntTy::U8));
                let pty = Ty::Ptr(crate::syntax::FOREIGN_REGION.into(), u8s);
                Ok(Lowered::of(Some(Operand::Symbol(sym.to_string())), pty))
            }
            RawOp::PtrAddr => {
                let Some((p, ..)) = self.raw_ptr_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let usize_ty = MirTy::Fixed(IntTy::Usize);
                let a = self.temp(usize_ty, Rvalue::PtrAddr(p));
                Ok(Lowered::of(Some(a), Ty::Fixed(IntTy::Usize)))
            }
            RawOp::PtrCast => {
                let Some((p, ..)) = self.raw_ptr_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let u = self.subst_ty(&targs[0].0);
                let pty = Ty::Ptr(crate::syntax::FOREIGN_REGION.into(), Box::new(u));
                Ok(Lowered::of(Some(p), pty))
            }
            RawOp::PtrTag | RawOp::PtrTagOf | RawOp::PtrIsNull => {
                let Some((p, pointee, pty)) = self.raw_ptr_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let mt = self.cx.mir_ty(&pointee, span)?;
                let (_, align) = self.value_layout(&pointee, &mt);
                let usize_ty = Ty::Fixed(IntTy::Usize);
                match op {
                    RawOp::PtrTag => {
                        let Some(tag) = self.lower_expr(&args[1], Some(&usize_ty))? else {
                            return Ok(Lowered::of(None, Ty::Never));
                        };
                        let rv = Rvalue::PtrTag { ptr: p, tag, align };
                        Ok(Lowered::of(Some(self.temp(MirTy::Ptr, rv)), pty))
                    }
                    RawOp::PtrTagOf => {
                        let rv = Rvalue::PtrTagOf(p, align);
                        let mty = MirTy::Fixed(IntTy::Usize);
                        Ok(Lowered::of(Some(self.temp(mty, rv)), usize_ty))
                    }
                    _ => {
                        let rv = Rvalue::PtrIsNull(p, align);
                        Ok(Lowered::of(Some(self.temp(MirTy::Bool, rv)), Ty::Bool))
                    }
                }
            }
            RawOp::PtrSlice | RawOp::PtrSliceMut => {
                let Some((p, pointee, _)) = self.raw_ptr_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let Some(n) = self.lower_expr(&args[1], Some(&Ty::Fixed(IntTy::Usize)))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let mutbl = Mutability::of(op == RawOp::PtrSliceMut);
                let view = self.temp(MirTy::Struct(LayoutId::VIEW), Rvalue::Aggregate(vec![p, n]));
                let sty = Ty::Slice(Box::new(pointee));
                Ok(Lowered::of(
                    Some(view),
                    Ty::Borrow(mutbl, Box::new(sty), None),
                ))
            }
            RawOp::SlicePtr => {
                let Lowered {
                    op: Some(s),
                    ty: sty,
                    ..
                } = self.lower_expr_full(&args[0], None)?
                else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let Ty::Borrow(_, inner, _) = &sty else {
                    return Err("`slice_ptr` takes a slice borrow".to_string().into());
                };
                let Ty::Slice(elem) = &**inner else {
                    return Err("`slice_ptr` takes a slice borrow".to_string().into());
                };
                // A view names no region: the pointer's is the expected type's, else the
                // unit's ambient one (as the checker types it, and as `bytes_storage` does).
                let reg = match expected {
                    Some(Ty::Ptr(at, _)) => at.clone(),
                    _ => (self.reg_subst.get(AMBIENT).cloned()).unwrap_or_else(|| AMBIENT.into()),
                };
                let pty = Ty::Ptr(reg, elem.clone());
                let (ptr, _) = self.view_parts(s);
                Ok(Lowered::of(Some(ptr), pty))
            }
            // The scalar value is the `unsafe` code's assertion: the `u32` itself (R-Char).
            RawOp::CharFromU32Unchecked => {
                let Some(u) = self.lower_expr(&args[0], Some(&Ty::Fixed(IntTy::U32)))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                Ok(Lowered::of(Some(u), Ty::Char))
            }
            // A `Layout` is two words (decision 653): `layout_array` saturates its
            // size, so an allocation of an overflowing array fails instead of being small.
            RawOp::LayoutOf | RawOp::LayoutArray | RawOp::LayoutNew => {
                let usize_ty = Ty::Fixed(IntTy::Usize);
                let (size, align) = if op == RawOp::LayoutNew {
                    let Some(size) = self.lower_expr(&args[0], Some(&usize_ty))? else {
                        return Ok(Lowered::of(None, Ty::Never));
                    };
                    let Some(align) = self.lower_expr(&args[1], Some(&usize_ty))? else {
                        return Ok(Lowered::of(None, Ty::Never));
                    };
                    (size, align)
                } else {
                    let t = self.subst_ty(&targs[0].0);
                    let mt = self.cx.mir_ty(&t, span)?;
                    let (s, a) = self.value_layout(&t, &mt);
                    let s = Operand::Fixed(IntTy::Usize, s as i128);
                    let size = if op == RawOp::LayoutArray {
                        let Some(n) = self.lower_expr(&args[0], Some(&usize_ty))? else {
                            return Ok(Lowered::of(None, Ty::Never));
                        };
                        let rv = Rvalue::SaturatingArith(SaturatingOp::Mul, IntTy::Usize, n, s);
                        self.temp(MirTy::Fixed(IntTy::Usize), rv)
                    } else {
                        s
                    };
                    (size, Operand::Fixed(IntTy::Usize, a as i128))
                };
                let l = self.layout_value(size, align)?;
                let lty = Ty::Named(crate::check::LAYOUT.into(), None, Vec::new());
                Ok(Lowered::of(Some(l), lty))
            }
            // An immediate of the instance's layout, the one its values are laid out by.
            RawOp::SizeOf | RawOp::AlignOf => {
                let t = self.subst_ty(&targs[0].0);
                let mt = self.cx.mir_ty(&t, span)?;
                let (s, a) = self.value_layout(&t, &mt);
                let n = if op == RawOp::SizeOf { s } else { a };
                let v = Operand::Fixed(IntTy::Usize, n as i128);
                Ok(Lowered::of(Some(v), Ty::Fixed(IntTy::Usize)))
            }
            // A storage block is its address and its size (decision 668).
            RawOp::MemPtr | RawOp::MemIntoPtr => {
                let Lowered {
                    op: Some(v),
                    ty: vty,
                    ..
                } = self.lower_expr_full(&args[0], None)?
                else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let mty = MirTy::Struct(LayoutId::MEM);
                let (m, reg) = match (op, vty) {
                    (RawOp::MemPtr, Ty::Borrow(_, inner, _)) => {
                        let Ty::Mem(reg) = *inner else {
                            return Err("`mem_ptr` takes a block borrow".to_string().into());
                        };
                        let m = self.raw_load(v, &mty);
                        (Operand::local(m, mty), reg)
                    }
                    (RawOp::MemIntoPtr, Ty::Mem(reg)) => (v, reg),
                    (_, t) => {
                        return Err(format!("`{}` of a `{t}`", op.name()).into());
                    }
                };
                let (p, _) = self.mem_fields(m);
                let p = self.temp(MirTy::Ptr, Rvalue::Use(p));
                Ok(Lowered::of(
                    Some(p),
                    Ty::Ptr(reg, Box::new(Ty::Fixed(IntTy::U8))),
                ))
            }
            RawOp::MemFromPtr => {
                let Some((p, _, pty)) = self.raw_ptr_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let Some(n) = self.lower_expr(&args[1], Some(&Ty::Fixed(IntTy::Usize)))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let Ty::Ptr(reg, _) = pty else {
                    return Err("`mem_from_ptr` takes a raw pointer".to_string().into());
                };
                Ok(Lowered::of(Some(self.mem_value(p, n)?), Ty::Mem(reg)))
            }
            RawOp::AllocRaw => {
                let t = self.subst_ty(&targs[0].0);
                let mt = self.cx.mir_ty(&t, span)?;
                let (cid, cptr) = self.resolve_cap_arg(&caps[0])?;
                let Some(n) = self.lower_expr(&args[0], Some(&Ty::Fixed(IntTy::Usize)))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let reg = cid.region().unwrap_or_else(|| HEAP_REG.into());
                let pty = Ty::Ptr(reg, Box::new(t.clone()));
                let align = raw_align(args.get(1), self.value_layout(&t, &mt).1, span)?;
                let bytes = self.raw_scale(n, &mt);
                let align = Operand::Fixed(IntTy::Usize, align as i128);
                let p = self.emit_alloc_storage(&cid, &cptr, bytes, align, span)?;
                Ok(Lowered::of(p, pty))
            }
            RawOp::PtrOffset => {
                let Some((p, pointee, pty)) = self.raw_ptr_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let mt = self.cx.mir_ty(&pointee, span)?;
                let Some(i) = self.lower_expr(&args[1], Some(&Ty::Fixed(IntTy::Usize)))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let q = self.temp(
                    MirTy::Ptr,
                    // Wrapping, as Rust's `wrapping_add`: a step out of the block and back, or
                    // of a null pointer, is defined (std/raw.weir `ptr_offset`).
                    Rvalue::PtrIndex {
                        ty: mt,
                        ptr: p,
                        index: i,
                        inbounds: false,
                    },
                );
                Ok(Lowered::of(Some(q), pty))
            }
            RawOp::PtrRead => {
                let Some((p, pointee, _)) = self.raw_ptr_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let mt = self.cx.mir_ty(&pointee, span)?;
                let local = self.raw_load(p, &mt);
                Ok(Lowered::of(Some(Operand::local(local, mt)), pointee))
            }
            RawOp::PtrRef | RawOp::PtrMut => {
                // A borrow of the slot is the slot's address in MIR, as `&x` of a place is.
                let Some((p, pointee, _)) = self.raw_ptr_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let mutbl = Mutability::of(op == RawOp::PtrMut);
                Ok(Lowered::of(
                    Some(p),
                    Ty::Borrow(mutbl, Box::new(pointee), None),
                ))
            }
            RawOp::PtrWrite => {
                let Some((p, pointee, _)) = self.raw_ptr_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let Some(v) = self.lower_expr(&args[1], Some(&pointee))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                self.push_stmt(MirStmt::PtrStore { ptr: p, val: v });
                Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
            }
            // Both move `n` slots at `T`'s alignment: `ptr_copy`'s ranges are disjoint (the
            // `raw` monitor's obligation), one `llvm.memcpy`; `ptr_move`'s may overlap, one
            // `llvm.memmove`.
            RawOp::PtrCopy | RawOp::PtrMove => {
                let Some((src, pointee, _)) = self.raw_ptr_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let Some((dst, _, _)) = self.raw_ptr_arg(&args[1])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let mt = self.cx.mir_ty(&pointee, span)?;
                let Some(n) = self.lower_expr(&args[2], Some(&Ty::Fixed(IntTy::Usize)))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let len = self.raw_scale(n, &mt);
                self.push_stmt(MirStmt::MemMove {
                    dst,
                    src,
                    len,
                    elem: Some(mt),
                    disjoint: op == RawOp::PtrCopy,
                });
                Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
            }
            RawOp::FreeRaw => {
                let (fcid, fptr) = self.resolve_cap_arg(&caps[0])?;
                let Some((p, pointee, _)) = self.raw_ptr_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let mt = self.cx.mir_ty(&pointee, span)?;
                let Some(n) = self.lower_expr(&args[1], Some(&Ty::Fixed(IntTy::Usize)))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let size = self.raw_scale(n, &mt);
                self.emit_free_cap(&fcid, fptr, (p, size), span)?;
                Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
            }
            RawOp::DestroyRaw => {
                let Some((p, pointee, _)) = self.raw_ptr_arg(&args[0])? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let mt = self.cx.mir_ty(&pointee, span)?;
                let local = self.raw_load(p, &mt);
                // With no explicit capabilities, the pointee's glue resolves its own lexically.
                let explicit = if caps.is_empty() {
                    None
                } else {
                    Some(
                        caps.iter()
                            .map(|c| self.resolve_cap_arg(c))
                            .collect::<Res<Vec<_>>>()?,
                    )
                };
                self.emit_destroy_site(local, &pointee, explicit, span)?;
                Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
            }
        }
    }

    /// A raw pointer argument: its operand, its pointee type, and its pointer type. `None` when
    /// the argument diverges.
    fn raw_ptr_arg(&mut self, e: &'p Expr) -> Res<Option<(Operand, Ty, Ty)>> {
        let Lowered {
            op: Some(p),
            ty: pty,
            ..
        } = self.lower_expr_full(e, None)?
        else {
            return Ok(None);
        };
        let Ty::Ptr(_, pointee) = &pty else {
            return Err("a raw pointer built-in takes a raw pointer"
                .to_string()
                .into());
        };
        let pointee = (**pointee).clone();
        Ok(Some((p, pointee, pty)))
    }

    /// `n` values of `mt` as a byte count (`usize`), LLVM's alloc size of `mt` times `n`.
    fn raw_scale(&mut self, n: Operand, mt: &MirTy) -> Operand {
        self.temp(
            MirTy::Fixed(IntTy::Usize),
            Rvalue::SizeOf { ty: *mt, count: n },
        )
    }

    /// `bytes_storage(b)`: the address of the bytes `b` borrows.
    pub(super) fn lower_bytes_storage(&mut self, args: &'p [Expr]) -> ExprRes {
        let Lowered {
            op: Some(b),
            ty: bty,
            ..
        } = self.lower_expr_full(&args[0], None)?
        else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let reg = self
            .reg_subst
            .get(AMBIENT)
            .cloned()
            .unwrap_or_else(|| AMBIENT.into());
        let p = match &bty {
            Ty::Borrow(_, inner, _) if matches!(**inner, Ty::Slice(..)) => self.view_parts(b).0,
            _ => b,
        };
        Ok(Lowered::of(
            Some(p),
            Ty::Ptr(reg, Box::new(Ty::Fixed(IntTy::U8))),
        ))
    }

    /// `ptr_align_offset(p, a)`: the bytes from `p` to the next multiple of `a`.
    pub(super) fn lower_ptr_align_offset(&mut self, args: &'p [Expr]) -> ExprRes {
        let usize_ty = Ty::Fixed(IntTy::Usize);
        let Some(p) = self.lower_expr(&args[0], None)? else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let Some(a) = self.lower_expr(&args[1], Some(&usize_ty))? else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let off = self.temp(MirTy::Fixed(IntTy::Usize), Rvalue::PtrAlignOffset(p, a));
        Ok(Lowered::of(Some(off), usize_ty))
    }
}
