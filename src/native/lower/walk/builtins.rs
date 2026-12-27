//! Built-in calls: region owners, generation-checked pools, atomics and `Mutex`.

use super::*;

use crate::native::KEEP_ELIDED;

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn lower_builtin(
        &mut self,
        b: Builtin,
        targs: &'p [(Ty, Span)],
        caps: &'p [CapArg],
        args: &'p [Expr],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        match b {
            Builtin::Raw(op) => self.lower_raw_builtin(op, targs, caps, args, expected, span),
            Builtin::Array(ArrayOp::Empty) => {
                let ty = self.empty_array(targs, span)?;
                let arr = self.cx.mir_ty(&ty, span)?;
                let t = self.temp_local(arr, Rvalue::ZeroInit(arr));
                Ok(Lowered::of(Some(Operand::local(t, arr)), ty))
            }
            Builtin::Array(op) => self.lower_array_builtin(op, caps, args, expected, span),
            Builtin::Arena => self.lower_region_owner(b, RegionClass::Arena, caps, span),
            Builtin::TrackedArena => self.lower_region_owner(b, RegionClass::Tracked, caps, span),
            Builtin::Pool => self.lower_region_owner(b, RegionClass::Pool, caps, span),
            Builtin::Queue => self.lower_queue_new(expected),
            Builtin::Push => {
                let Some(kop) = self.lower_expr(&args[1], None)? else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                let q = self.lower_place(&args[0])?;
                self.lower_push(q, kop)
            }
            Builtin::Pop => {
                let q = self.lower_place(&args[0])?;
                self.lower_pop(q, span)
            }
            Builtin::DropEmpty => {
                let q = self.lower_place(&args[0])?;
                self.lower_drop_empty(q)
            }
            // Native code keeps no simulated thread: a migration observes nothing.
            Builtin::Migrate => Ok(Lowered::of(Some(Operand::Unit), Ty::Unit)),
            Builtin::Replace => self.lower_replace(args, span),
            Builtin::Swap => self.lower_swap(args, span),
            Builtin::Unbox => self.lower_unbox(caps, &args[0], span),
            Builtin::Coin => {
                let dst = self.new_local(MirTy::Bool);
                self.rt(Some(Place::local(dst, MirTy::Bool)), RtFn::Coin, Vec::new());
                Ok(Lowered::of(
                    Some(Operand::local(dst, MirTy::Bool)),
                    Ty::Bool,
                ))
            }
            Builtin::Choice => {
                let Lowered { op: Some(n), .. } = self.lower_expr_full(&args[0], Some(&Ty::Int))?
                else {
                    return Ok(Lowered::of(None, Ty::Int));
                };
                let v = self.rt_value(MirTy::Int, RtFn::Choice, vec![n]);
                Ok(Lowered::of(Some(v), Ty::Int))
            }
            // The simulated tree is the runtime's, one per process: the `Loopback` capability
            // names it and carries nothing (R-Device clause 13).
            Builtin::DiskUnsynced => {
                let Lowered { op: Some(who), .. } =
                    self.lower_expr_full(&args[0], Some(&Ty::Int))?
                else {
                    return Ok(Lowered::of(None, Ty::Int));
                };
                let v = self.rt_value(MirTy::Int, RtFn::DiskUnsynced, vec![who]);
                Ok(Lowered::of(Some(v), Ty::Int))
            }
            Builtin::DiskSettle => {
                let Lowered { op: Some(who), .. } =
                    self.lower_expr_full(&args[0], Some(&Ty::Int))?
                else {
                    return Ok(Lowered::of(None, Ty::Int));
                };
                let Lowered { op: Some(how), .. } =
                    self.lower_expr_full(&args[1], Some(&Ty::Int))?
                else {
                    return Ok(Lowered::of(None, Ty::Int));
                };
                let v = self.rt_value(MirTy::Int, RtFn::DiskSettle, vec![who, how]);
                Ok(Lowered::of(Some(v), Ty::Int))
            }
            // The `&Fd` operand is the descriptor's address, as a device op's (`FdRef`).
            Builtin::DiskLose => {
                let Some(f) = self.lower_expr(&args[0], None)? else {
                    return Ok(Lowered::of(None, Ty::Int));
                };
                let Lowered { op: Some(how), .. } =
                    self.lower_expr_full(&args[1], Some(&Ty::Int))?
                else {
                    return Ok(Lowered::of(None, Ty::Int));
                };
                let v = self.rt_value(MirTy::Int, RtFn::DiskLose, vec![f, how]);
                Ok(Lowered::of(Some(v), Ty::Int))
            }
            Builtin::Rc(count) => {
                let (cid, cptr) = self.resolve_cap_arg(&caps[0])?;
                let reg: String = cid.region().unwrap_or_else(|| HEAP_REG.into());
                let Lowered {
                    op: Some(vop),
                    ty: mut vty,
                    ..
                } = self.lower_expr_full(&args[0], None)?
                else {
                    return Ok(Lowered::of(None, Ty::Rc(count, reg, Box::new(Ty::Unit))));
                };
                if let Ty::Named(n, h, _) = &mut vty
                    && h.is_none()
                    && self.type_has_home(n)
                {
                    *h = Some(reg.as_str().into());
                }
                let vmty = self.cx.mir_ty(&vty, args[0].span)?;
                let layout = self.rc_cell_layout(&vty, &vmty);
                let val_loc = self.temp_local(vmty, Rvalue::Use(vop));
                let vop = Operand::local(val_loc, vmty);
                let owned = [(val_loc, &vty)];
                let Some(block) = self.emit_alloc_of(&cid, &cptr, layout, &owned, span)? else {
                    return Ok(Lowered::of(None, Ty::Rc(count, reg, Box::new(vty))));
                };
                let cell = self.temp_local(MirTy::Ptr, Rvalue::Use(block));
                // The header ends where the payload starts (`rc_payload_offset`).
                let pad = super::storage::rc_payload_offset(self.value_layout(&vty, &vmty).1);
                let pad = pad - RC_HDR;
                let cell = Operand::local(cell, MirTy::Ptr);
                let hdr = if pad == 0 {
                    cell
                } else {
                    self.temp(MirTy::Ptr, Rvalue::PtrAdd(cell, Operand::Int(pad as i64)))
                };
                let payload = self.new_local(MirTy::Ptr);
                self.rt(
                    Some(Place::local(payload, MirTy::Ptr)),
                    RtFn::RcInit,
                    vec![hdr],
                );
                let deref_rc = Place::deref(payload, vmty);
                self.assign(deref_rc, Rvalue::Use(vop));
                // An arena cell is registered so the arena's release runs the glue of a cell
                // still held then. A heap or abstract-region cell's glue runs only at its last
                // handle (`emit_destroy_rc`); a cycle leaks the cells and skips their glue, as
                // in the interpreter (core.md R-RegionRef clause 10).
                if self.cx.needs_destroy_call(&vty) && cid.is_arena() {
                    let arena = self.arena_operand_for(&cid, &cptr, &reg)?;
                    let stored = self.note_stored(&reg, &vty);
                    let kind = self.cx.glue_kind(&stored);
                    self.rt(
                        None,
                        RtFn::RcRegister,
                        vec![
                            arena,
                            Operand::Int(kind),
                            Operand::local(payload, MirTy::Ptr),
                        ],
                    );
                }
                Ok(Lowered::of(
                    Some(Operand::local(payload, MirTy::Ptr)),
                    Ty::Rc(count, reg, Box::new(vty)),
                ))
            }
            Builtin::RcClone(_) => {
                let Lowered {
                    op: Some(rop),
                    ty: rty,
                    ..
                } = self.lower_expr_full(&args[0], None)?
                else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                let Ty::Borrow(_, inner, _) = &rty else {
                    return Err(Outside::at(
                        format!("`rc_clone` takes `&` of an `Rc`, not `{rty}`"),
                        span,
                    ));
                };
                let Ty::Rc(count, reg, payload) = &**inner else {
                    return Err(Outside::at(
                        format!("`rc_clone` takes `&` of an `Rc`, not `{rty}`"),
                        span,
                    ));
                };
                let slot = self.temp_local(MirTy::Ptr, Rvalue::Use(rop));
                let handle = self.temp_local(
                    MirTy::Ptr,
                    Rvalue::Use(Operand::Place(Place::deref(slot, MirTy::Ptr))),
                );
                // An `Arc`'s increment is atomic and relaxed: the handle it copies is held, so
                // the count cannot reach zero meanwhile (decision 775).
                let func = match count {
                    Count::Plain => RtFn::RcInc,
                    Count::Atomic => RtFn::ArcInc,
                };
                self.rt(None, func, vec![Operand::local(handle, MirTy::Ptr)]);
                Ok(Lowered::of(
                    Some(Operand::local(handle, MirTy::Ptr)),
                    Ty::Rc(*count, reg.clone(), payload.clone()),
                ))
            }
            Builtin::AllocRef | Builtin::LeakRef => {
                let (arena_addr, reg, owner_ty) = self.owner_operand(&args[0], span)?;
                let is_tracked = matches!(owner_ty, Ty::Owner(RegionClass::Tracked, ..));
                let Lowered {
                    op: Some(vop),
                    ty: mut vty,
                    ..
                } = self.lower_expr_full(&args[1], None)?
                else {
                    return Ok(Lowered::of(None, Ty::RRef(reg, Box::new(Ty::Unit))));
                };
                if let Ty::Named(n, h, _) = &mut vty
                    && h.is_none()
                    && self.type_has_home(n)
                {
                    *h = Some(reg.as_str().into());
                }
                let vmty = self.cx.mir_ty(&vty, args[1].span)?;
                let (vsize, valign) = self.value_layout(&vty, &vmty);
                self.note_cost(|| crate::native::cost::Note::Alloc {
                    op: ALLOC_OP,
                    by: "an arena".into(),
                    at: span,
                });
                let ref_ptr = self.temp_local(
                    MirTy::Ptr,
                    Rvalue::ArenaAlloc {
                        arena: arena_addr.clone(),
                        size: vsize,
                        align: valign,
                    },
                );
                let deref_ref = Place::deref(ref_ptr, vmty);
                self.assign(deref_ref, Rvalue::Use(vop));
                // Every tracked value gets its destructor-list node (kind 0: no glue), so the
                // arena's chunk requests are the interpreter's (`storage::TRACK_NODE`).
                if b == Builtin::AllocRef && is_tracked {
                    let stored = self.note_stored(&reg, &vty);
                    let kind = if self.cx.needs_destroy_call(&vty) {
                        self.cx.glue_kind(&stored)
                    } else {
                        0
                    };
                    self.rt(
                        None,
                        RtFn::TrackedRegister,
                        vec![
                            arena_addr,
                            Operand::Int(kind),
                            Operand::local(ref_ptr, MirTy::Ptr),
                        ],
                    );
                }
                Ok(Lowered::of(
                    Some(Operand::local(ref_ptr, MirTy::Ptr)),
                    Ty::RRef(reg, Box::new(vty)),
                ))
            }
            Builtin::Proved(_) => self.lower_proved_arith(b, args, expected, span),
            Builtin::Add
            | Builtin::Sub
            | Builtin::Mul
            | Builtin::Div
            | Builtin::Rem
            | Builtin::Shl
            | Builtin::Shr => self.lower_panic_arith(b, caps, args, expected, span),
            Builtin::BitAnd => self.lower_bitwise(b, BitOp::And, args, expected),
            Builtin::BitOr => self.lower_bitwise(b, BitOp::Or, args, expected),
            Builtin::BitXor | Builtin::BitNot => self.lower_bitwise(b, BitOp::Xor, args, expected),
            Builtin::Unwrap | Builtin::Expect => {
                self.lower_panic_unwrap(b, targs, caps, args, span)
            }
            Builtin::PanicBounds => {
                let cap = self.resolve_cap_arg(&caps[0])?;
                let usize_ty = Ty::Fixed(IntTy::Usize);
                let mut ops = Vec::with_capacity(2);
                for a in args {
                    let Some(op) = self.lower_expr(a, Some(&usize_ty))? else {
                        return Ok(Lowered::of(None, Ty::Never));
                    };
                    ops.push(coerce_to(&usize_ty, op));
                }
                let [i, n] = <[Operand; 2]>::try_from(ops)
                    .map_err(|_| outside("`panic_bounds` without its two operands", span))?;
                // The failing arm of a bound its caller tests (std's checked accessors).
                self.note_bounds(true, span);
                self.emit_bounds_panic(&cap, (i, n), span)?;
                self.emit_unreachable();
                Ok(Lowered::of(None, Ty::Never))
            }
            Builtin::PanicDetail => {
                let cap = self.resolve_cap_arg(&caps[0])?;
                let [m, detail] = args else {
                    return Err(outside("`panic_detail` without its two operands", span));
                };
                let view = Ty::byte_view(Mutability::Shared);
                let Some(m) = self.lower_expr(m, Some(&Ty::Str))? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let Some(d) = self.lower_arg(detail, &view)? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let parts = self.view_parts(d);
                self.emit_detail_panic(&cap, m, parts, span)?;
                self.emit_unreachable();
                Ok(Lowered::of(None, Ty::Never))
            }
            Builtin::CheckedAdd
            | Builtin::CheckedSub
            | Builtin::CheckedMul
            | Builtin::CheckedDiv
            | Builtin::CheckedRem => self.lower_checked_arith(b, args, expected),
            Builtin::SaturatingAdd => {
                self.lower_saturating_arith((b, SaturatingOp::Add), args, expected)
            }
            Builtin::SaturatingSub => {
                self.lower_saturating_arith((b, SaturatingOp::Sub), args, expected)
            }
            Builtin::SaturatingMul => {
                self.lower_saturating_arith((b, SaturatingOp::Mul), args, expected)
            }
            Builtin::Bits(op) => self.lower_bits(op, args, expected, span),
            Builtin::SpinLoop => {
                self.push_stmt(MirStmt::SpinHint);
                Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
            }
            Builtin::Prefetch | Builtin::PrefetchWrite => {
                let Some(ptr) = self.lower_expr(&args[0], None)? else {
                    return Ok(Lowered::of(None, Ty::Never));
                };
                let write = b == Builtin::PrefetchWrite;
                self.push_stmt(MirStmt::Prefetch { ptr, write });
                Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
            }
            Builtin::Fence | Builtin::CompilerFence => {
                let ord = self.parse_ordering(&args[0], args[0].span)?;
                self.push_stmt(MirStmt::Fence {
                    ord,
                    single_thread: b == Builtin::CompilerFence,
                });
                Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
            }
            Builtin::SelectUnpredictable => self.lower_select_unpredictable(args, expected, span),
            Builtin::Float(op) => self.lower_float_op(op, targs, args, expected),
            Builtin::Simd(op) => self.lower_simd_op(op, targs, caps, args, span),
            Builtin::Convert(op) => {
                let conv = match op {
                    ConvertOp::From => Conversion::Total(ConvertKind::From),
                    ConvertOp::Wrap => Conversion::Total(ConvertKind::Wrap),
                    ConvertOp::Sat => Conversion::Total(ConvertKind::Sat),
                    ConvertOp::TryFrom => Conversion::Checked,
                    ConvertOp::Nearest => Conversion::Total(ConvertKind::Nearest),
                };
                self.lower_convert(b, conv, targs, args, span)
            }
            Builtin::Gen(op) => self.lower_gen_op(op, caps, args, expected, span),
            Builtin::Atomic(op) => self.lower_atomic_op(op, targs, args, expected, span),
            Builtin::Mutex => self.lower_mutex_new(targs, args, expected, span),
            Builtin::Slots => self.lower_slots_new(caps, expected, span),
            Builtin::Slot(op) => self.lower_slot_builtin(op, args, span),
            Builtin::Task => self.lower_task(&args[0], None, span),
            Builtin::TaskIn => self.lower_task(&args[1], Some(&args[0]), span),
            Builtin::SlotSubmit => self.lower_slot_submit(caps, args, span),
            Builtin::SysRun => self.lower_sys_run(args, span),
            Builtin::SysTry => self.lower_sys_try(args, span),
            Builtin::SysRunIn => self.lower_sys_run_in(args, span),
            Builtin::Device(op) => Err(outside(format_args!("`{}`", op.name()), span)),
            Builtin::Bytes(op) => self.lower_bytes_builtin(op, caps, args, span),
            Builtin::Word(op) => self.lower_word_builtin(op, targs, caps, args, span),
        }
    }

    fn lower_gen_op(
        &mut self,
        op: GenOp,
        caps: &'p [CapArg],
        args: &'p [Expr],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        let b = Builtin::Gen(op);
        match op {
            GenOp::New => {
                let (pool_addr, reg, _) = self.owner_operand(&args[0], span)?;
                let elem_exp = match expected.map(|t| self.subst_ty(t)) {
                    Some(Ty::Gen(_, inner)) => Some(*inner),
                    _ => None,
                };
                let Lowered {
                    op: Some(vop),
                    ty: mut vty,
                    ..
                } = self.lower_expr_full(&args[1], elem_exp.as_ref())?
                else {
                    return Ok(Lowered::of(None, Ty::Gen(reg, Box::new(Ty::Unit))));
                };
                let vop = match (&elem_exp, &vty) {
                    (Some(Ty::Fixed(it)), Ty::Int) => {
                        vty = Ty::Fixed(*it);
                        coerce_int_op(*it, vop)
                    }
                    _ => vop,
                };
                if let Ty::Named(n, h, _) = &mut vty
                    && h.is_none()
                    && self.type_has_home(n)
                {
                    *h = Some(reg.as_str().into());
                }
                let vmty = self.cx.mir_ty(&vty, args[1].span)?;
                let (size, align) = self.value_layout(&vty, &vmty);
                self.note_cost(|| crate::native::cost::Note::Alloc {
                    op: ALLOC_OP,
                    by: "a pool".into(),
                    at: span,
                });
                let h_loc = self.temp_local(
                    MirTy::Int,
                    Rvalue::PoolAlloc {
                        pool: pool_addr.clone(),
                        size,
                        align,
                    },
                );
                let (_, ptr_loc) =
                    self.pool_check(pool_addr.clone(), Operand::local(h_loc, MirTy::Int));
                let deref_p = Place::deref(ptr_loc, vmty);
                self.assign(deref_p, Rvalue::Use(vop));
                let stored = self.note_stored(&reg, &vty);
                if self.cx.needs_destroy_call(&vty) {
                    let kind = self.cx.glue_kind(&stored);
                    self.rt(
                        None,
                        RtFn::PoolRegister,
                        vec![
                            pool_addr,
                            Operand::local(h_loc, MirTy::Int),
                            Operand::Int(kind),
                        ],
                    );
                }
                Ok(Lowered::of(
                    Some(Operand::local(h_loc, MirTy::Int)),
                    Ty::Gen(reg, Box::new(vty)),
                ))
            }
            GenOp::Get => {
                let cap = self.resolve_cap_arg(&caps[0])?;
                let Lowered {
                    op: Some(gop),
                    ty: gty,
                    ..
                } = self.lower_expr_full(&args[0], None)?
                else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                let Ty::Gen(reg, inner) = gty else {
                    return Err(Outside::at(format!("`gen_get` on non-`Gen` `{gty}`"), span));
                };
                let elem_ty = *inner;
                let elem_mty = self.cx.mir_ty(&elem_ty, span)?;
                let pool_addr = self.pool_addr(&reg, span)?;
                let (ok, ptr_loc) = self.pool_check(pool_addr, gop);
                self.trap_unless(&cap, ok, Operand::Str(STALE_HANDLE.into()), span, |_| {})?;
                let deref_p = Place::deref(ptr_loc, elem_mty);
                let dst = self.temp_local(elem_mty, Rvalue::Use(Operand::Place(deref_p)));
                Ok(Lowered::of(Some(Operand::local(dst, elem_mty)), elem_ty))
            }
            GenOp::Set => {
                let cap = self.resolve_cap_arg(&caps[0])?;
                let Lowered {
                    op: Some(gop),
                    ty: gty,
                    ..
                } = self.lower_expr_full(&args[0], None)?
                else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                let Ty::Gen(reg, inner) = gty else {
                    return Err(Outside::at(format!("`gen_set` on non-`Gen` `{gty}`"), span));
                };
                let elem_ty = *inner;
                let Some(vop) = self.lower_expr(&args[1], Some(&elem_ty))? else {
                    return Ok(Lowered::of(None, elem_ty));
                };
                let vop = coerce_to(&elem_ty, vop);
                let elem_mty = self.cx.mir_ty(&elem_ty, span)?;
                let pool_addr = self.pool_addr(&reg, span)?;
                let (ok, ptr_loc) = self.pool_check(pool_addr, gop);
                let msg = Operand::Str(STALE_HANDLE.into());
                // The value is the built-in's own operand: a panic that unwinds destroys it
                // (R-Edge clause 11).
                let val = self.temp_local(elem_mty, Rvalue::Use(vop));
                let depth = self.guards.len();
                if self.destroy_runs(&elem_ty, None) {
                    self.guard(UnwindGuard::Destroy(val, elem_ty.clone(), span));
                }
                let trapped = self.trap_unless(&cap, ok, msg, span, |_| {});
                self.guards.truncate(depth);
                trapped?;
                let deref_p = Place::deref(ptr_loc, elem_mty);
                let dst = self.temp_local(elem_mty, Rvalue::Use(Operand::Place(deref_p.clone())));
                let vop = Operand::local(val, elem_mty);
                self.assign(deref_p, Rvalue::Use(vop));
                Ok(Lowered::of(Some(Operand::local(dst, elem_mty)), elem_ty))
            }
            GenOp::Free | GenOp::Live => {
                let (pool_addr, _, _) = self.owner_operand(&args[0], span)?;
                let Lowered {
                    op: Some(gop),
                    ty: gty,
                    ..
                } = self.lower_expr_full(&args[1], None)?
                else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                let Ty::Gen(_, inner) = gty else {
                    return Err(Outside::at(format!("`{b}` on non-`Gen` `{gty}`"), span));
                };
                let elem_ty = *inner;
                if op == GenOp::Live {
                    let (ok, _) = self.pool_check(pool_addr, gop);
                    return Ok(Lowered::of(Some(ok), Ty::Bool));
                }
                let cap = self.resolve_cap_arg(&caps[0])?;
                let elem_mty = self.cx.mir_ty(&elem_ty, span)?;
                let (size, align) = self.value_layout(&elem_ty, &elem_mty);
                let ok_loc = self.new_local(MirTy::Bool);
                let ptr_loc = self.new_local(MirTy::Ptr);
                self.push_stmt(MirStmt::PoolFree {
                    pool: pool_addr.clone(),
                    handle: gop,
                    ok_dst: Place::local(ok_loc, MirTy::Bool),
                    ptr_dst: Place::local(ptr_loc, MirTy::Ptr),
                });
                let ok = Operand::local(ok_loc, MirTy::Bool);
                self.trap_unless(&cap, ok, Operand::Str(STALE_HANDLE.into()), span, |_| {})?;
                let deref_p = Place::deref(ptr_loc, elem_mty);
                let dst = self.temp_local(elem_mty, Rvalue::Use(Operand::Place(deref_p)));
                // The node's storage goes back to the pool's backing (`free(block)`).
                self.rt(
                    None,
                    RtFn::PoolNodeFree,
                    vec![
                        pool_addr,
                        Operand::local(ptr_loc, MirTy::Ptr),
                        Operand::Int(size as i64),
                        Operand::Int(align as i64),
                    ],
                );
                Ok(Lowered::of(Some(Operand::local(dst, elem_mty)), elem_ty))
            }
        }
    }

    /// The region of the owner, of type `ty` through any borrows, that `e` names or borrows as a
    /// field of `self` (`self.nodes`, `&self.nodes`, `*self.nodes`): in a handler's code the one
    /// its brand names, else the instance's `_`; in drop glue the struct's home. `None` for any
    /// other expression.
    pub(super) fn self_owner_region(&self, mut e: &Expr, ty: &Ty) -> Option<String> {
        while let ExprKind::Borrow(_, b) | ExprKind::Deref(b, _) = &e.kind {
            e = b;
        }
        let Ty::Owner(_, brand, _) = under_borrows(ty) else {
            return None;
        };
        if !matches!(&e.kind, ExprKind::Field(b, _)
            if matches!(&b.kind, ExprKind::Var(v) if v == "self"))
        {
            return None;
        }
        if self.clause_self.is_some() {
            let brand = brand.as_deref().filter(|b| *b != HEAP_REG);
            return Some(self.region_of(brand.unwrap_or(crate::syntax::AMBIENT)));
        }
        self.drop_self.as_ref().and_then(|(.., home)| home.clone())
    }

    /// The address of the region owner `e` names as a built-in's operand, the region it owns
    /// and its type (R-Home clause 6): an owner local or one a variable borrows, through any
    /// borrows and derefs (`p`, `*p`, `**m`), the field holding its holder's home owner
    /// (`c.nodes`, `(*c).nodes`), or a handler's state field (`self.nodes`, `*self.nodes`: the
    /// region its brand names, the instance's `_`).
    fn owner_operand(&mut self, e: &'p Expr, span: Span) -> Res<(Operand, String, Ty)> {
        let (mut place, mut ty, region) = match &e.kind {
            ExprKind::Field(b, f) if !matches!(&b.kind, ExprKind::Var(v) if v == "self") => {
                let (bp, bt) = self.lower_place(b)?;
                let mut holder = &bt;
                while let Ty::Borrow(_, t, _) | Ty::Boxed(_, t) | Ty::Rc(_, _, t) = holder {
                    holder = t;
                }
                let region = match holder {
                    Ty::Named(_, Some(h), _) => Some(h.to_string()),
                    _ => None,
                };
                let (p, t) = self.field_place(bp, bt, f, span)?;
                (p, t, region)
            }
            _ => {
                let (p, t) = self.lower_place(e)?;
                let region = match owner_var(e) {
                    Some(x) => self.lookup_var(x).and_then(|vb| vb.region_id.clone()),
                    None => self.self_owner_region(e, &t),
                };
                (p, t, region)
            }
        };
        while let Ty::Borrow(_, t, _) = ty {
            let mty = self.cx.mir_ty(&t, span)?;
            place.proj.push(PlaceElem::Deref(mty));
            place.ty = mty;
            ty = *t;
        }
        let what = crate::print::expr(e);
        if !matches!(ty, Ty::Owner(..)) {
            return Err(Outside::at(format!("`{what}` holds no region owner"), span));
        }
        let region =
            region.ok_or_else(|| Outside::at(format!("`{what}` names no region"), span))?;
        Ok((self.addr_of_place(place), region, ty))
    }

    /// Checks `handle`'s generation in `pool`: whether it is live, and the local of a pointer to
    /// its slot.
    fn pool_check(&mut self, pool: Operand, handle: Operand) -> (Operand, LocalId) {
        let ok_loc = self.new_local(MirTy::Bool);
        let ptr_loc = self.new_local(MirTy::Ptr);
        self.push_stmt(MirStmt::PoolCheck {
            pool,
            handle,
            ok_dst: Place::local(ok_loc, MirTy::Bool),
            ptr_dst: Place::local(ptr_loc, MirTy::Ptr),
        });
        (Operand::local(ok_loc, MirTy::Bool), ptr_loc)
    }

    fn parse_ordering(&self, e: &Expr, span: Span) -> Res<AtomicOrd> {
        let ExprKind::Var(name) = &e.kind else {
            return Err(Outside::at("expected compile-time `Ordering`", span));
        };
        AtomicOrd::from_name(name)
            .ok_or_else(|| Outside::at(format!("unknown ordering `{name}`"), span))
    }

    fn lower_atomic_op(
        &mut self,
        op: AtomicOp,
        targs: &'p [(Ty, Span)],
        args: &'p [Expr],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        let b = Builtin::Atomic(op);
        let explicit_t = targs.first().map(|(t, _)| self.subst_ty(t));
        if op == AtomicOp::New {
            let exp_elem = explicit_t.or_else(|| match expected.map(|t| self.subst_ty(t)) {
                Some(Ty::Atomic(inner)) => Some(*inner),
                _ => None,
            });
            let Lowered {
                op: Some(vop),
                ty: vty,
                ..
            } = self.lower_expr_full(&args[0], exp_elem.as_ref())?
            else {
                return Ok(Lowered::of(None, Ty::Atomic(Box::new(Ty::Int))));
            };
            let elem_ty = exp_elem.unwrap_or(vty);
            let vop = coerce_to(&elem_ty, vop);
            let mty = self.cx.mir_ty(&elem_ty, span)?;
            let dst = self.temp_local(mty, Rvalue::Use(vop));
            return Ok(Lowered::of(
                Some(Operand::local(dst, mty)),
                Ty::Atomic(Box::new(elem_ty)),
            ));
        }
        if op == AtomicOp::IntoInner {
            // The cell is owned: its word, read by a plain load.
            let exp_cell = explicit_t.map(|t| Ty::Atomic(Box::new(t)));
            let Lowered {
                op: Some(cell),
                ty: cty,
                ..
            } = self.lower_expr_full(&args[0], exp_cell.as_ref())?
            else {
                return Ok(Lowered::of(None, Ty::Unit));
            };
            let Ty::Atomic(elem_ty) = cty else {
                return Err(Outside::at(format!("`{b}` on non-atomic `{cty}`"), span));
            };
            let mty = self.cx.mir_ty(&elem_ty, span)?;
            let dst = self.temp_local(mty, Rvalue::Use(cell));
            return Ok(Lowered::of(Some(Operand::local(dst, mty)), *elem_ty));
        }
        let Lowered {
            op: Some(aptr),
            ty: aty,
            ..
        } = self.lower_expr_full(&args[0], None)?
        else {
            return Ok(Lowered::of(None, Ty::Unit));
        };
        let elem_ty = match aty {
            Ty::Borrow(_, inner, _) => match *inner {
                Ty::Atomic(t) => explicit_t.unwrap_or(*t),
                other => {
                    return Err(Outside::at(format!("`{b}` on non-atomic `{other}`"), span));
                }
            },
            other => {
                return Err(Outside::at(format!("`{b}` on non-atomic `{other}`"), span));
            }
        };
        let elem_mty = self.cx.mir_ty(&elem_ty, span)?;
        match op {
            AtomicOp::Load => {
                let ord = self.parse_ordering(&args[1], args[1].span)?;
                let dst = self.new_local(elem_mty);
                self.push_stmt(MirStmt::AtomicMemLoad {
                    ty: elem_mty,
                    ptr: aptr,
                    ord,
                    dst: Place::local(dst, elem_mty),
                });
                Ok(Lowered::of(Some(Operand::local(dst, elem_mty)), elem_ty))
            }
            AtomicOp::Store => {
                let Some(vop) = self.lower_expr(&args[1], Some(&elem_ty))? else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                let vop = coerce_to(&elem_ty, vop);
                let ord = self.parse_ordering(&args[2], args[2].span)?;
                self.push_stmt(MirStmt::AtomicMemStore {
                    ty: elem_mty,
                    ptr: aptr,
                    val: vop,
                    ord,
                });
                Ok(Lowered::of(Some(Operand::Unit), Ty::Unit))
            }
            AtomicOp::Swap
            | AtomicOp::FetchAdd
            | AtomicOp::FetchSub
            | AtomicOp::FetchAnd
            | AtomicOp::FetchOr
            | AtomicOp::FetchXor
            | AtomicOp::FetchMax
            | AtomicOp::FetchMin => {
                let Some(vop) = self.lower_expr(&args[1], Some(&elem_ty))? else {
                    return Ok(Lowered::of(None, elem_ty));
                };
                let vop = coerce_to(&elem_ty, vop);
                let ord = self.parse_ordering(&args[2], args[2].span)?;
                // `Int` is a signed 64-bit word; a fixed-width cell compares as its type does.
                let signed = !matches!(elem_ty, Ty::Fixed(it) if !it.signed());
                let rmw_op = match op {
                    AtomicOp::Swap => AtomicRmwOp::Xchg,
                    AtomicOp::FetchAdd => AtomicRmwOp::Add,
                    AtomicOp::FetchSub => AtomicRmwOp::Sub,
                    AtomicOp::FetchAnd => AtomicRmwOp::And,
                    AtomicOp::FetchOr => AtomicRmwOp::Or,
                    AtomicOp::FetchXor => AtomicRmwOp::Xor,
                    AtomicOp::FetchMax if signed => AtomicRmwOp::Max,
                    AtomicOp::FetchMax => AtomicRmwOp::UMax,
                    AtomicOp::FetchMin if signed => AtomicRmwOp::Min,
                    AtomicOp::FetchMin => AtomicRmwOp::UMin,
                    AtomicOp::New
                    | AtomicOp::Load
                    | AtomicOp::Store
                    | AtomicOp::CompareExchange
                    | AtomicOp::CompareExchangeWeak
                    | AtomicOp::IntoInner => unreachable!("not a read-modify-write"),
                };
                let dst = self.new_local(elem_mty);
                self.push_stmt(MirStmt::AtomicRmw {
                    op: rmw_op,
                    ty: elem_mty,
                    ptr: aptr,
                    val: vop,
                    ord,
                    dst: Place::local(dst, elem_mty),
                });
                Ok(Lowered::of(Some(Operand::local(dst, elem_mty)), elem_ty))
            }
            AtomicOp::CompareExchange | AtomicOp::CompareExchangeWeak => {
                let strength = if op == AtomicOp::CompareExchangeWeak {
                    CasStrength::Weak
                } else {
                    CasStrength::Strong
                };
                let Some(old_op) = self.lower_expr(&args[1], Some(&elem_ty))? else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                let Some(new_op) = self.lower_expr(&args[2], Some(&elem_ty))? else {
                    return Ok(Lowered::of(None, Ty::Unit));
                };
                let old_op = coerce_to(&elem_ty, old_op);
                let new_op = coerce_to(&elem_ty, new_op);
                let succ = self.parse_ordering(&args[3], args[3].span)?;
                let fail = self.parse_ordering(&args[4], args[4].span)?;
                let val_loc = self.new_local(elem_mty);
                let ok_loc = self.new_local(MirTy::Bool);
                self.push_stmt(MirStmt::AtomicCmpXchg {
                    ty: elem_mty,
                    ptr: aptr,
                    expected: old_op,
                    new: new_op,
                    succ,
                    fail,
                    strength,
                    val_dst: Place::local(val_loc, elem_mty),
                    ok_dst: Place::local(ok_loc, MirTy::Bool),
                });
                let inst_targs = vec![elem_ty.clone(), elem_ty];
                let (mname, ok_layout) = self.cx.prelude_variant("Result", &inst_targs, "Ok")?;
                let (_, err_layout) = self.cx.prelude_variant("Result", &inst_targs, "Err")?;
                let emty = MirTy::Struct(mname);
                let dst = self.new_local(emty);
                let ok_bb = self.new_block();
                let err_bb = self.new_block();
                let join_bb = self.new_block();
                self.branch(Operand::local(ok_loc, MirTy::Bool), ok_bb, err_bb);
                let val = Operand::local(val_loc, elem_mty);
                for (bb, layout) in [(ok_bb, &ok_layout), (err_bb, &err_layout)] {
                    self.cur = Some(bb);
                    self.write_variant(dst, mname, layout, vec![val.clone()]);
                    self.terminate(Terminator::Goto(join_bb));
                }
                self.cur = Some(join_bb);
                Ok(Lowered::of(
                    Some(Operand::local(dst, emty)),
                    Ty::Named("Result".into(), None, inst_targs),
                ))
            }
            AtomicOp::New | AtomicOp::IntoInner => unreachable!("lowered above"),
        }
    }

    fn lower_mutex_new(
        &mut self,
        targs: &'p [(Ty, Span)],
        args: &'p [Expr],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        let exp_elem = targs.first().map(|(t, _)| self.subst_ty(t)).or_else(|| {
            match expected.map(|t| self.subst_ty(t)) {
                Some(Ty::Mutex(inner)) => Some(*inner),
                _ => None,
            }
        });
        let Lowered {
            op: Some(vop),
            ty: vty,
            ..
        } = self.lower_expr_full(&args[0], exp_elem.as_ref())?
        else {
            return Ok(Lowered::of(None, Ty::Mutex(Box::new(Ty::Unit))));
        };
        let elem_ty = exp_elem.unwrap_or(vty);
        let vop = coerce_to(&elem_ty, vop);
        let elem_mty = self.cx.mir_ty(&elem_ty, span)?;
        let sname = self.cx.ensure_mutex_layout(&elem_ty, elem_mty);
        let mty = MirTy::Struct(sname);
        let dst = self.temp_local(mty, Rvalue::Aggregate(vec![Operand::Int(0), vop]));
        Ok(Lowered::of(
            Some(Operand::local(dst, mty)),
            Ty::Mutex(Box::new(elem_ty)),
        ))
    }

    /// A `[p]` site whose check every check of it found entailed by the facts
    /// (`Index::entailed`, core.md §1.3): computed as its proved form, with no check (design
    /// decision 20). Under `WEIR_KEEP_ELIDED=1` it is lowered as written instead, and each of
    /// its own checks' failures aborts naming the site (`elided`): the reference differential,
    /// where a wrong record shows as that abort rather than as undefined behaviour.
    pub(super) fn lower_entailed(
        &mut self,
        callee: &str,
        targs: &'p [(Ty, Span)],
        caps: &'p [CapArg],
        args: &'p [Expr],
        expected: Option<&Ty>,
        span: Span,
    ) -> ExprRes {
        let b = Builtin::from_name(callee).expect("only a built-in's site is recorded");
        if *KEEP_ELIDED {
            self.elided = true;
            return self.lower_builtin(b, targs, caps, args, expected, span);
        }
        match b {
            Builtin::Add
            | Builtin::Sub
            | Builtin::Div
            | Builtin::Rem
            | Builtin::Shl
            | Builtin::Shr => self.lower_proved_arith(b, args, expected, span),
            _ => self.lower_builtin(b, targs, &[], args, expected, span),
        }
    }

    /// `unbox[caps](b)` (docs/research/unbox.md): the payload loaded out of the box, then the
    /// box's block reclaimed as `destroy[caps]` of a box whose payload has no glue would.
    pub(super) fn lower_unbox(&mut self, caps: &'p [CapArg], arg: &'p Expr, span: Span) -> ExprRes {
        let Lowered {
            op: Some(b), ty, ..
        } = self.lower_expr_full(arg, None)?
        else {
            return Ok(Lowered::of(None, Ty::Never));
        };
        let Ty::Boxed(reg, inner) = &ty else {
            return Err("`unbox` takes a box".to_string().into());
        };
        let payload = box_payload(reg, inner).into_owned();
        let smty = self.cx.mir_ty(inner, span)?;
        let block = self.temp_local(MirTy::Ptr, Rvalue::Use(b));
        let out = self.new_local(smty);
        let from = Operand::Place(Place::deref(block, smty));
        self.assign(Place::local(out, smty), Rvalue::Use(from));
        let explicit = (caps.iter().map(|c| self.resolve_cap_arg(c))).collect::<Res<Vec<_>>>()?;
        let saved = std::mem::replace(&mut self.site_frees, explicit);
        let freed = self.emit_box_free(block, (reg, inner, smty), span);
        self.site_frees = saved;
        freed?;
        Ok(Lowered::of(Some(Operand::local(out, smty)), payload))
    }
}
