//! `unsafe { … }`, `Ptr[r] T` and the raw built-ins (systems.md §3; R-UnsafeScope,
//! R-UnsafeOpaque, R-RawRegion).

use super::builtins::alloc_region;
use super::*;
use crate::syntax::RawOp;

/// R-UnsafeScope clause 3's message for the `resize` clause's block parameter `m`.
pub(super) fn lent_msg(m: &str) -> String {
    format!(
        "`{m}` borrows the block of the caller's live allocation that `resize` lends: outside `unsafe {{ … }}` the clause only forwards it to an `Alloc`'s `resize`, since a block taken out of `*{m}` could be freed or handed out while the allocation still holds its elements"
    )
}

/// The prelude's `Layout`.
fn layout_ty() -> Ty {
    Ty::Named(index::LAYOUT.into(), None, Vec::new())
}

impl<'p> Checker<'p> {
    /// R-Escape clause 2: `who`, whose own `body` makes a pointer of an address, which says nothing
    /// of what lends the storage there, declares the origins of a result `ret` that holds a borrow.
    pub(super) fn address_read(
        &mut self,
        who: &str,
        (ret, at): (&Ty, Span),
        params: &[Param],
        body: &Block,
    ) {
        if ret.declared_origins().is_some() {
            return;
        }
        let of_address = |e: &Expr| {
            matches!(&e.kind, ExprKind::Call { callee, .. }
                if Builtin::from_name(callee) == Some(Builtin::Raw(RawOp::PtrFromAddr)))
        };
        let Some(call) = walk::find_expr(body, of_address).map(|e| e.span) else {
            return;
        };
        let mut held = Vec::new();
        self.borrow_positions(ret, &mut held);
        if !held.iter().any(|t| matches!(t, Ty::Borrow(..))) {
            return;
        }
        let lender = (params.iter())
            .find(|p| matches!(p.ty, Ty::Borrow(..)))
            .map_or("", |p| p.name.as_str());
        let msg = format!(
            "{who} makes a pointer of an address, which names no lender, and its result holds a borrow: declare what that borrows (`-> &{{{lender}}} T`)"
        );
        let notes = vec![Note {
            span: call,
            msg: "the pointer is made here".to_string(),
            surface: None,
        }];
        self.err_noted(Rule::Escape, at, msg, notes);
    }

    /// `unsafe { b }`: the block, with the raw operations admitted inside it.
    pub(super) fn check_unsafe(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        b: &Block,
        expected: Option<&Ty>,
    ) -> ExprInfo {
        ctx.unsafe_depth += 1;
        ctx.unsafe_code = true;
        let info = self.check_block_typed(ctx, flow, b, expected);
        ctx.unsafe_depth -= 1;
        info
    }

    /// R-UnsafeScope clause 6: building a raw-holding struct outside `unsafe`.
    pub(super) fn raw_struct_lit(&mut self, ctx: &Ctx, n: &str, span: Span) {
        if ctx.unsafe_depth == 0 && self.idx.unsafe_fields(n) {
            let msg = if n == index::LAYOUT {
                "`Layout` is the request an allocator is handed: safe code forwards the one it holds, and only `unsafe` code makes one (`layout_of`, `layout_array`, `layout_new`)".to_string()
            } else {
                format!(
                    "`{n}` holds a raw pointer: build one inside `unsafe {{ … }}`, or through its functions"
                )
            };
            self.err(Rule::UnsafeScope, span, msg);
        }
    }

    /// R-UnsafeScope clause 6: a write (assignment or `&mut` borrow) to `place` outside
    /// `unsafe`, when some field step of it belongs to a raw-holding struct.
    pub(super) fn raw_field_write(&mut self, ctx: &Ctx, place: &Expr, span: Span) {
        if ctx.unsafe_depth > 0 {
            return;
        }
        if let Some(n) = self.raw_step(ctx, place) {
            let msg = format!(
                "a field of `{n}` holds part of its raw pointer's invariant: write it inside `unsafe {{ … }}`, or through its functions"
            );
            self.err(Rule::UnsafeScope, span, msg);
        }
    }

    /// R-UnsafeScope clause 6: a shared borrow of `place` outside `unsafe` whose value holds a
    /// synchronised cell, when some field step of it belongs to a raw-holding struct: an
    /// `Atomic` or `Mutex` is written through `&`, so lending it lends a write (decision 2282).
    pub(super) fn raw_field_share(&mut self, ctx: &Ctx, place: &Expr, span: Span) {
        if ctx.unsafe_depth > 0 {
            return;
        }
        if let Some(n) = self.raw_step(ctx, place) {
            let msg = format!(
                "a field of `{n}` holds part of its raw pointer's invariant, and this borrow lends a cell written through `&`: borrow it inside `unsafe {{ … }}`, or use its functions"
            );
            self.err(Rule::UnsafeScope, span, msg);
        }
    }

    /// The raw-holding struct a field step of place `e` belongs to, if any, read off the types
    /// alone: a write there may change its shape (R-ShapeStable clause 3).
    pub(super) fn raw_step(&self, ctx: &Ctx, e: &Expr) -> Option<String> {
        match &e.kind {
            ExprKind::Field(b, _) => {
                let own = self
                    .pure_place(ctx, b)
                    .and_then(|p| match strip_pointers(&p.ty) {
                        Ty::Named(n, _, _) if self.idx.unsafe_fields(n) => Some(n.to_string()),
                        _ => None,
                    });
                own.or_else(|| self.raw_step(ctx, b))
            }
            ExprKind::Deref(b, _) => self.raw_step(ctx, b),
            _ => None,
        }
    }

    /// A raw built-in (`alloc_raw`, `ptr_*`, `free_raw`, `destroy_raw`).
    pub(super) fn check_raw(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        op: RawOp,
        s: &BuiltinSite,
    ) -> ExprInfo {
        let &BuiltinSite {
            targs,
            caps,
            args,
            span,
            expected,
            ..
        } = s;
        if op.is_unsafe() && ctx.unsafe_depth == 0 {
            self.err(
                Rule::UnsafeScope,
                span,
                format!(
                    "`{}` may break memory safety: write it inside `unsafe {{ … }}`",
                    op.name()
                ),
            );
        }
        match op {
            RawOp::AllocRaw => {
                self.check_alloc_raw(ctx, flow, targs, caps, &args[0], args.get(1), span)
            }
            RawOp::PtrOffset => {
                let (p, mut info) = self.raw_ptr_arg(ctx, flow, &args[0], op);
                self.usize_operand(ctx, flow, &args[1], &mut info.eff);
                info.ty = p.map_or(Ty::Error, |(r, t)| Ty::Ptr(r, Box::new(t)));
                info
            }
            RawOp::PtrRead => {
                let (p, info) = self.raw_ptr_arg(ctx, flow, &args[0], op);
                let Some((r, t)) = p else {
                    return ExprInfo::new(Ty::Error, info.eff);
                };
                self.opaque_check(&t, args[0].span);
                // A value read out of region storage may borrow whatever was stored there.
                let origins = if self.carries_borrow(&t) {
                    self.region_store_origins(ctx, flow, &r)
                } else {
                    BTreeSet::new()
                };
                ExprInfo::new(t, info.eff).with_origins(origins)
            }
            RawOp::PtrRef | RawOp::PtrMut => {
                let (p, info) = self.raw_ptr_arg(ctx, flow, &args[0], op);
                let Some((r, t)) = p else {
                    return ExprInfo::new(Ty::Error, info.eff);
                };
                self.opaque_check(&t, args[0].span);
                // A borrow of the slot lives in `r`'s storage: it ends with `r`'s owner, and a
                // read through it may borrow whatever was stored there.
                let origins = self.region_store_origins(ctx, flow, &r);
                let m = Mutability::of(op == RawOp::PtrMut);
                let ty = Ty::Borrow(m, Box::new(t), None);
                ExprInfo::new(ty, info.eff).with_origins(origins)
            }
            RawOp::PtrWrite => {
                let (p, mut info) = self.raw_ptr_arg(ctx, flow, &args[0], op);
                let want = p.as_ref().map(|(_, t)| t);
                let v = self.check_expr_expected(ctx, flow, &args[1], want);
                info.eff.join(v.eff);
                if let Some((r, t)) = p {
                    self.raw_slot_write(ctx, &r, Some(&args[0]));
                    self.opaque_check(&t, args[0].span);
                    self.expect_ty(&t, &v.ty, args[1].span);
                    if !info.exposed {
                        let dr = self.drop_row(&t);
                        self.note_destroyed(ctx, &dr, Some(&r));
                    }
                    if self.carries_borrow(&t) {
                        self.store_into_region(ctx, flow, &r, &v.origins, args[1].span);
                    }
                }
                ExprInfo::new(Ty::Unit, info.eff)
            }
            RawOp::PtrCopy | RawOp::PtrMove => {
                let (src, mut info) = self.raw_ptr_arg(ctx, flow, &args[0], op);
                let (dst, d) = self.raw_ptr_arg(ctx, flow, &args[1], op);
                info.eff.join(d.eff);
                self.usize_operand(ctx, flow, &args[2], &mut info.eff);
                if let (Some((rs, ts)), Some((rd, td))) = (src, dst) {
                    self.raw_slot_write(ctx, &rd, None);
                    self.opaque_check(&ts, args[0].span);
                    self.expect_ty(&ts, &td, args[1].span);
                    if !d.exposed {
                        let dr = self.drop_row(&td);
                        self.note_destroyed(ctx, &dr, Some(&rd));
                    }
                    if self.carries_borrow(&ts) {
                        let moved = self.region_store_origins(ctx, flow, &rs);
                        self.store_into_region(ctx, flow, &rd, &moved, args[1].span);
                    }
                }
                ExprInfo::new(Ty::Unit, info.eff)
            }
            RawOp::FreeRaw => {
                let (p, mut info) = self.raw_ptr_arg(ctx, flow, &args[0], op);
                self.usize_operand(ctx, flow, &args[1], &mut info.eff);
                let Some((r, _)) = p else {
                    return ExprInfo::new(Ty::Unit, info.eff);
                };
                self.raw_slot_write(ctx, &r, None);
                let here = self.region_cap_eff(ctx, flow, caps, Role::Free, &r, op, span);
                info.eff.join(here);
                ExprInfo::new(Ty::Unit, info.eff)
            }
            RawOp::ResizeRaw | RawOp::ReallocRaw => {
                let (p, mut info) = self.raw_ptr_arg(ctx, flow, &args[0], op);
                self.usize_operand(ctx, flow, &args[1], &mut info.eff);
                self.usize_operand(ctx, flow, &args[2], &mut info.eff);
                if let Some(a) = args.get(3) {
                    let elem = p.as_ref().map_or(&Ty::Error, |(_, t)| t);
                    self.align_operand(ctx, flow, op, a, elem, &mut info.eff);
                }
                let Some((r, t)) = p else {
                    let ty = if op == RawOp::ReallocRaw {
                        Ty::Error
                    } else {
                        Ty::Bool
                    };
                    return ExprInfo::new(ty, info.eff);
                };
                self.raw_slot_write(ctx, &r, None);
                if op == RawOp::ReallocRaw {
                    self.opaque_check(&t, args[0].span);
                }
                let here = self.region_cap_eff(ctx, flow, caps, Role::Alloc, &r, op, span);
                info.eff.join(here);
                // The block may move: the allocation is at the address returned (decision 1241).
                let ty = if op == RawOp::ReallocRaw {
                    Ty::Ptr(r, Box::new(t))
                } else {
                    Ty::Bool
                };
                ExprInfo::new(ty, info.eff)
            }
            // The bytes of a buffer as storage of the allocator whose clause this is: only an
            // allocator with a region of its own has storage no capability gave it, and that
            // storage lives as long as the instance, so the bytes must too (R-Store clause 6).
            RawOp::BytesStorage => {
                let b = self.check_expr(ctx, flow, &args[0]);
                // A byte buffer: a `&mut` byte array, or a `&mut` byte view.
                let is_bytes = match &b.ty {
                    Ty::Borrow(Mutability::Mut, t, _) => {
                        matches!(&**t, Ty::Array(_, e) if **e == Ty::Fixed(IntTy::U8))
                            || b.ty.is_byte_view(Mutability::Mut)
                    }
                    _ => false,
                };
                if !is_bytes && b.ty != Ty::Error {
                    let msg = format!(
                        "`bytes_storage` takes a `&mut Array[n] u8` or a `&mut Slice u8`, found `{}`",
                        b.ty
                    );
                    self.err(Rule::Type, args[0].span, msg);
                }
                let own = ctx.clause.as_ref().and_then(|c| c.own_storage.clone());
                let Some(r) = own else {
                    let msg = "`bytes_storage` makes storage of an allocator's own region: write it in a clause of an `Alloc` or `Free` handler without `region`";
                    self.err(Rule::UnsafeScope, span, msg);
                    return ExprInfo::new(Ty::Error, b.eff);
                };
                self.own_storage_operand(ctx, &args[0]);
                ExprInfo::new(Ty::Ptr(r, Box::new(Ty::Fixed(IntTy::U8))), b.eff)
            }
            // Mark bits keep the pointer's type, region and provenance (R-Provenance clause 3).
            RawOp::PtrTag => {
                let (p, mut info) = self.raw_ptr_arg(ctx, flow, &args[0], op);
                self.usize_operand(ctx, flow, &args[1], &mut info.eff);
                info.ty = p.map_or(Ty::Error, |(r, t)| Ty::Ptr(r, Box::new(t)));
                info
            }
            RawOp::PtrTagOf => {
                let (_, info) = self.raw_ptr_arg(ctx, flow, &args[0], op);
                ExprInfo::new(USIZE, info.eff)
            }
            RawOp::PtrIsNull => {
                let (_, info) = self.raw_ptr_arg(ctx, flow, &args[0], op);
                ExprInfo::new(Ty::Bool, info.eff)
            }
            // The pointer with no provenance (R-Provenance clause 2), of the region the context
            // expects, else the unit's ambient region's, as a written `_` names it (`heap` in
            // `main`, decision 203): it reaches no storage, so any region is sound.
            RawOp::PtrNull => {
                let Some((t, s)) = targs.first() else {
                    return ExprInfo::of(Ty::Error);
                };
                self.check_ty_wf_in(t, Some(ctx), *s);
                let t = self.written_regions(ctx, t, *s);
                let r = match expected {
                    Some(Ty::Ptr(r, _)) => r.clone(),
                    _ => self.ambient_id(),
                };
                ExprInfo::of(Ty::Ptr(r, Box::new(t)))
            }
            // An address C handed out names no Weir storage, so the pointer is `foreign`'s and
            // only `unsafe` reaches through it (systems.md §3.5).
            RawOp::PtrFromAddr => {
                let Some((t, s)) = targs.first() else {
                    return ExprInfo::of(Ty::Error);
                };
                self.check_ty_wf_in(t, Some(ctx), *s);
                let t = self.written_regions(ctx, t, *s);
                let mut eff = Eff::default();
                self.usize_operand(ctx, flow, &args[0], &mut eff);
                ExprInfo::new(Ty::Ptr(FOREIGN_REGION.into(), Box::new(t)), eff)
            }
            RawOp::FnAddr => {
                let prog = self.idx.program();
                let named = match &args[0].kind {
                    ExprKind::Str(s) => {
                        (prog.externs.iter()).any(|x| x.symbol() == Some(&**s))
                            || prog.fns.iter().any(|f| f.export.as_deref() == Some(&**s))
                    }
                    _ => false,
                };
                if !named {
                    let msg = "`fn_addr` takes the symbol of a C function, written as a string: one an extern of the program links, or an export's";
                    self.err(Rule::Link, args[0].span, msg);
                }
                let u8s = Box::new(Ty::Fixed(IntTy::U8));
                ExprInfo::of(Ty::Ptr(FOREIGN_REGION.into(), u8s))
            }
            RawOp::PtrAddr => {
                let (_, info) = self.raw_ptr_arg(ctx, flow, &args[0], op);
                ExprInfo::new(USIZE, info.eff)
            }
            // A Weir region's block is typed once, so only memory C lays out is read as another
            // type (R-Provenance clause 5).
            RawOp::PtrCast => {
                let Some((u, s)) = targs.first() else {
                    return ExprInfo::of(Ty::Error);
                };
                self.check_ty_wf_in(u, Some(ctx), *s);
                let u = self.written_regions(ctx, u, *s);
                let (p, info) = self.raw_ptr_arg(ctx, flow, &args[0], op);
                if let Some((r, t)) = p {
                    if r != FOREIGN_REGION {
                        let msg = format!(
                            "`ptr_cast` takes a `Ptr[foreign] T`, found `Ptr[{r}] {t}`: a block of a Weir region holds the type it was allocated for"
                        );
                        self.err(Rule::Type, args[0].span, msg);
                    }
                    self.literals.elems.insert(args[0].id, t);
                }
                ExprInfo::new(Ty::Ptr(FOREIGN_REGION.into(), Box::new(u)), info.eff)
            }
            RawOp::PtrAlignOffset => {
                let (_, mut info) = self.raw_ptr_arg(ctx, flow, &args[0], op);
                self.usize_operand(ctx, flow, &args[1], &mut info.eff);
                ExprInfo::new(USIZE, info.eff)
            }
            RawOp::DestroyRaw => {
                let (p, mut info) = self.raw_ptr_arg(ctx, flow, &args[0], op);
                let Some((r, t)) = p else {
                    return ExprInfo::new(Ty::Unit, info.eff);
                };
                self.raw_slot_write(ctx, &r, Some(&args[0]));
                self.opaque_check(&t, args[0].span);
                let origins = self.region_store_origins(ctx, flow, &r);
                let caps = (!caps.is_empty()).then_some(caps);
                let d = self.check_destroy_value(ctx, flow, caps, &t, origins, "*p", span);
                info.eff.join(d.eff);
                ExprInfo::new(Ty::Unit, info.eff)
            }
            // A view of `n` slots is a borrow of each, as `ptr_ref`/`ptr_mut` of one (decision 429).
            // The view names no region: where its slots live is its origins, the region's owner
            // where this unit binds it (decision 12554), as `ptr_ref`'s. A mutable view needs no
            // slot initialised, so it is where its storage takes the `T`s written through it: a
            // raw store into `r` (R-TypeBound clause 10), unless its slots are ones a view
            // already exposed (`ExprInfo::exposed`).
            RawOp::PtrSlice | RawOp::PtrSliceMut => {
                let (p, mut info) = self.raw_ptr_arg(ctx, flow, &args[0], op);
                self.usize_operand(ctx, flow, &args[1], &mut info.eff);
                let Some((r, t)) = p else {
                    return ExprInfo::new(Ty::Error, info.eff);
                };
                self.opaque_check(&t, args[0].span);
                if op == RawOp::PtrSliceMut && !info.exposed {
                    let dr = self.drop_row(&t);
                    self.note_destroyed(ctx, &dr, Some(&r));
                }
                let origins = self.region_store_origins(ctx, flow, &r);
                let view = Ty::Slice(Box::new(t));
                let m = Mutability::of(op == RawOp::PtrSliceMut);
                let ty = Ty::Borrow(m, Box::new(view), None);
                ExprInfo::new(ty, info.eff).with_origins(origins)
            }
            // The pointer carries no origin: a `Ptr` names its region, and only `unsafe` reads it.
            // A view names none, so the pointer's is the one only the result names (R-Home clause
            // 8, decision 10800): the expected type's, else the unit's ambient one. Safe code
            // reads through no `Ptr`, and a store through it keeps only referents' origins. Taken
            // from a view reached through `&mut` (`s`, or `&*s` of such a local `s`), it points
            // into slots that view exposes: a store through it, or a view of them, is charged
            // nothing more (`ExprInfo::exposed`).
            RawOp::SlicePtr => {
                let mut_view = |t: &Ty| matches!(t, Ty::Borrow(Mutability::Mut, v, _) if matches!(**v, Ty::Slice(_)));
                let reborrow = match &args[0].kind {
                    ExprKind::Borrow(_, place) => match &place.kind {
                        ExprKind::Deref(v, _) => ctx.var_local(v),
                        _ => None,
                    },
                    _ => None,
                };
                let reborrowed = reborrow.is_some_and(|id| mut_view(ctx.locals[id].ty()));
                let s = self.check_expr(ctx, flow, &args[0]);
                let exposed = reborrowed || mut_view(&s.ty);
                let slice = match &s.ty {
                    Ty::Borrow(_, v, _) => match &**v {
                        Ty::Slice(t) => {
                            let r = match expected {
                                Some(Ty::Ptr(r, _)) => r.clone(),
                                _ => self.ambient_id(),
                            };
                            Some(Ty::Ptr(r, t.clone()))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                let ty = slice.unwrap_or_else(|| {
                    if s.ty != Ty::Error {
                        let msg = format!("`slice_ptr` takes a `&Slice T`, found `{}`", s.ty);
                        self.err(Rule::Type, args[0].span, msg);
                    }
                    Ty::Error
                });
                let mut info = ExprInfo::new(ty, s.eff);
                info.exposed = exposed;
                info
            }
            // A storage block and its address (decision 653): the address carries no
            // origin, as `slice_ptr`'s does not; `mem_into_ptr` consumes the block.
            RawOp::MemPtr => {
                let m = self.check_expr(ctx, flow, &args[0]);
                let region = match &m.ty {
                    Ty::Borrow(_, t, _) => match &**t {
                        Ty::Mem(r) => Some(r.clone()),
                        _ => None,
                    },
                    _ => None,
                };
                let ty = self.mem_addr(region, &m.ty, "`mem_ptr` takes a `&Mem[r]`", args[0].span);
                ExprInfo::new(ty, m.eff)
            }
            RawOp::MemIntoPtr => {
                let m = self.check_expr(ctx, flow, &args[0]);
                let region = match &m.ty {
                    Ty::Mem(r) => Some(r.clone()),
                    _ => None,
                };
                let ty = self.mem_addr(
                    region,
                    &m.ty,
                    "`mem_into_ptr` takes a `Mem[r]`",
                    args[0].span,
                );
                ExprInfo::new(ty, m.eff)
            }
            RawOp::MemFromPtr => {
                let (p, mut info) = self.raw_ptr_arg(ctx, flow, &args[0], op);
                self.usize_operand(ctx, flow, &args[1], &mut info.eff);
                let Some((r, t)) = p else {
                    return ExprInfo::new(Ty::Error, info.eff);
                };
                if t != Ty::Fixed(IntTy::U8) && t != Ty::Error {
                    let msg = format!("`mem_from_ptr` takes a `Ptr[r] u8`, found `Ptr[{r}] {t}`");
                    self.err(Rule::Type, args[0].span, msg);
                }
                ExprInfo::new(Ty::Mem(r), info.eff)
            }
            // The only `Layout`s safe code holds are those it is handed (decision
            // 653); `unsafe` code makes them.
            RawOp::LayoutOf | RawOp::LayoutArray => {
                let mut eff = Eff::default();
                if let [(t, s)] = targs {
                    self.check_ty_wf_in(t, Some(ctx), *s);
                }
                if op == RawOp::LayoutArray {
                    self.usize_operand(ctx, flow, &args[0], &mut eff);
                }
                ExprInfo::new(layout_ty(), eff)
            }
            // A layout number of a well-formed type: no fact (R-LayoutConst's draft), so no
            // verdict reads it but through a `const`'s value (W-Const).
            RawOp::SizeOf | RawOp::AlignOf => {
                if let [(t, s)] = targs {
                    self.check_ty_wf_in(t, Some(ctx), *s);
                }
                ExprInfo::of(Ty::Fixed(IntTy::Usize))
            }
            RawOp::LayoutNew => {
                let mut eff = Eff::default();
                self.usize_operand(ctx, flow, &args[0], &mut eff);
                self.usize_operand(ctx, flow, &args[1], &mut eff);
                ExprInfo::new(layout_ty(), eff)
            }
            // That `u` is a scalar value is the `unsafe` code's assertion (R-Char).
            RawOp::CharFromU32Unchecked => {
                let u32_ty = Ty::Fixed(IntTy::U32);
                let u = self.check_expr_expected(ctx, flow, &args[0], Some(&u32_ty));
                self.expect_ty(&u32_ty, &u.ty, args[0].span);
                ExprInfo::new(Ty::Char, u.eff)
            }
        }
    }

    /// A raw built-in writes (or frees) slots of region `r`, the one `slot` points to when it
    /// writes one: unless an owner in this code holds `r`, whose storage is this code's own,
    /// they may be the element storage behind an `&mut` parameter (R-Footprint clause 7).
    fn raw_slot_write(&self, ctx: &mut Ctx, r: &str, slot: Option<&Expr>) {
        if ctx.region_binder(r).is_some() {
            return;
        }
        match slot {
            Some(p) => self.note_slot_write(ctx, p),
            None => self.note_raw_write(ctx),
        }
    }

    /// `alloc_raw<T>[a](n)` or `alloc_raw<T>[a](n, align)`: `n` uninitialised slots of `T` from
    /// `a`'s region, which `a.alloc` performs, as `new[a]` does, aligned to `T`'s alignment or
    /// to `align` when that is larger (W-Align clause 5).
    #[allow(clippy::too_many_arguments)]
    fn check_alloc_raw(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        targs: &[(Ty, Span)],
        caps: &[CapArg],
        n: &Expr,
        align: Option<&Expr>,
        span: Span,
    ) -> ExprInfo {
        let t = match targs {
            [(t, s)] => {
                let Some(t) = self.written_ty(ctx, t, *s) else {
                    return ExprInfo::of(Ty::Error);
                };
                self.opaque_check(&t, *s);
                t
            }
            _ => Ty::Error,
        };
        let mut eff = Eff::default();
        self.usize_operand(ctx, flow, n, &mut eff);
        if let Some(a) = align {
            self.align_operand(ctx, flow, RawOp::AllocRaw, a, &t, &mut eff);
        }
        let [cap] = caps else {
            self.err(
                Rule::Arity,
                span,
                format!(
                    "`alloc_raw` takes 1 `Alloc` capability, {} given",
                    caps.len()
                ),
            );
            return ExprInfo::new(Ty::Error, eff);
        };
        let Some(got) = self.alloc_cap(ctx, flow, "alloc_raw", cap) else {
            return ExprInfo::new(Ty::Error, eff);
        };
        // Its instance, and what that depends on, must still be owned once `n` is evaluated
        // (R-Owner clause 2, R-Escape), and no migration point may have left it behind.
        if !self.recheck_caps(ctx, flow, caps, &got) {
            return ExprInfo::new(Ty::Error, eff);
        }
        let region = alloc_region(&got[0]);
        let slots = ExprInfo::of(Ty::Unit);
        eff.join(self.check_allocation(ctx, flow, &got, &slots, "alloc_raw", span));
        ExprInfo::new(Ty::Ptr(region, Box::new(t)), eff)
    }

    /// The `Ptr[r] u8` address of a block of region `region`, or W-Type naming `found`.
    fn mem_addr(&mut self, region: Option<String>, found: &Ty, what: &str, span: Span) -> Ty {
        match region {
            Some(r) => Ty::Ptr(r, Box::new(Ty::Fixed(IntTy::U8))),
            None => {
                if *found != Ty::Error {
                    self.err(Rule::Type, span, format!("{what}, found `{found}`"));
                }
                Ty::Error
            }
        }
    }

    /// The one capability of `role` serving region `r` that `op` names, performed on here.
    #[allow(clippy::too_many_arguments)]
    fn region_cap_eff(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        caps: &[CapArg],
        role: Role,
        r: &str,
        op: RawOp,
        span: Span,
    ) -> Eff {
        let [cap] = caps else {
            let msg = format!(
                "`{}` takes 1 `{role:?}` capability, {} given",
                op.name(),
                caps.len()
            );
            self.err(Rule::Arity, span, msg);
            return Eff::default();
        };
        let Some(got) = self.resolve_caps(ctx, flow, std::slice::from_ref(cap)) else {
            return Eff::default();
        };
        let c = &got[0];
        let serves = alloc_region(c);
        let fits = if role == Role::Free {
            c.sig.role.frees()
        } else {
            c.sig.role == role
        };
        if !fits || serves != r {
            let msg = format!(
                "`{}` takes a `{role:?}` capability serving `{r}`, not `{}`",
                op.name(),
                c.sig.key()
            );
            self.err(Rule::Cap, cap.span, msg);
            return Eff::default();
        }
        // Its operands are evaluated: what it depends on must still be owned (R-Escape).
        if !self.recheck_caps(ctx, flow, caps, &got) {
            return Eff::default();
        }
        // Only the ops performed are entered: `free` or `resize`, not `alloc`'s A edge, except
        // that `realloc_raw` may perform all three, `alloc` with its A edge (decision 1241).
        let ops: &[&str] = match op {
            RawOp::FreeRaw => &["free"],
            RawOp::ReallocRaw => &["resize", "alloc", "free"],
            _ => &["resize"],
        };
        let mut here = self.enter_op(ctx, flow, c, ops[0], span);
        for o in &ops[1..] {
            here.join(self.op_eff(ctx, c, o));
        }
        let what = format!("`{}`", op.name());
        let loans = self.run_point(ctx, flow, (&here, Use::entering(&here)), span, &what);
        here.loans.join(loans);
        here
    }

    /// A slot count or offset operand `e`, a `usize`, its effects joined into `eff`.
    fn usize_operand(&mut self, ctx: &mut Ctx, flow: &mut Flow, e: &Expr, eff: &mut Eff) {
        let n = self.check_expr_expected(ctx, flow, e, Some(&USIZE));
        self.expect_ty(&USIZE, &n.ty, e.span);
        eff.join(n.eff);
    }

    /// The alignment operand `e` of `op` on slots of `elem` (W-Align clause 5): a `usize`
    /// literal or `const`, a power of two up to `Align::MAX`, and, where no type parameter is in
    /// scope to leave `elem`'s alignment open, at least `elem`'s; its effects joined into `eff`.
    fn align_operand(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        op: RawOp,
        e: &Expr,
        elem: &Ty,
        eff: &mut Eff,
    ) {
        self.usize_operand(ctx, flow, e, eff);
        let len = e.kind.as_len();
        // No value: its errors are reported at the `const` (R-Comptime clause 2).
        if matches!(len, Some(Len::Const(_, None))) || *elem == Ty::Error {
            return;
        }
        let least = if self.scope.tparams.is_empty() {
            self.idx.layout(elem).1 as u64
        } else {
            1
        };
        let fits = len
            .and_then(|l| l.value())
            .is_some_and(|a| a.is_power_of_two() && (least..=Align::MAX).contains(&a));
        if !fits {
            let msg = format!(
                "`{}`'s alignment is a literal or `usize` `const` power of two from `{elem}`'s alignment, {least}, to {}",
                op.name(),
                Align::MAX
            );
            self.err(Rule::Align, e.span, msg);
        }
    }

    /// A raw pointer argument: its region and pointee, and the argument's effects.
    fn raw_ptr_arg(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        e: &Expr,
        op: RawOp,
    ) -> (Option<(String, Ty)>, ExprInfo) {
        let info = self.check_expr(ctx, flow, e);
        match &info.ty {
            Ty::Ptr(r, t) => (Some((r.clone(), (**t).clone())), info),
            Ty::Error => (None, info),
            other => {
                let msg = format!("`{}` takes a `Ptr[r] T`, found `{other}`", op.name());
                self.err(Rule::Type, e.span, msg);
                (None, info)
            }
        }
    }

    /// What raw storage in region `r` may hold: everything stored into it, carried by its
    /// owner (R-RawRegion).
    fn region_store_origins(&self, ctx: &Ctx, flow: &Flow, r: &str) -> BTreeSet<usize> {
        match ctx.region_binder(r) {
            Some(id) => {
                let mut o = BTreeSet::from([id]);
                ctx.region_gains(flow, r, &mut o);
                o
            }
            _ => BTreeSet::new(),
        }
    }

    /// A value with `origins` stored into raw storage of region `r`: its owner depends on them,
    /// as a tracked owner on what it stores (R-RawRegion). A region with no owner in this code
    /// unit (`heap`, `_`, a region parameter) cannot carry them: R-Store clause 2.
    fn store_into_region(
        &mut self,
        ctx: &mut Ctx,
        flow: &mut Flow,
        r: &str,
        origins: &BTreeSet<usize>,
        span: Span,
    ) {
        if origins.is_empty() {
            return;
        }
        match (ctx.region_binder(r)).filter(|&id| ctx.received_home(id).is_none()) {
            Some(id) => self.gain_origins(ctx, flow, (id, &[]), origins, span),
            // Storage of a region no owner here holds outlives the call: it may keep only what
            // the arguments referred to, as a store through an `&mut` parameter may.
            _ if flow.reach(origins).is_subset(&ctx.referents) => {}
            _ => self.err(
                Rule::Store,
                span,
                format!("a borrow stored into raw storage of `{r}`, which no owner in this code holds, would outlive what it borrows"),
            ),
        }
    }

    /// R-Store at `bytes_storage(b)`: the bytes become storage of the allocator's own region,
    /// which allocations in it reach until the instance ends, so they must live as long: `b`
    /// is a borrow of a place under a field of `self`, the handler's state or what a field
    /// borrows, which the instance then holds a loan of for its life (`lend_storage`): written
    /// there, or a local bound to it (`storage_operands`). A local or a clause parameter's
    /// referent ends first.
    fn own_storage_operand(&mut self, ctx: &Ctx, b: &Expr) {
        if !(ctx.clause.as_ref()).is_some_and(|c| c.storage_operands.contains(&b.id)) {
            let msg = "`bytes_storage` makes these bytes storage of the allocator's own region, which lives as long as its instance: name bytes that live as long, under a field of `self` (`&mut self.buf`, `&mut *self.buf`)";
            self.err(Rule::Store, b.span, msg);
        }
    }

    /// R-UnsafeOpaque: raw storage holds only plain data: no continuation, queue, table, region
    /// owner or closure has a representation `unsafe` code can reach.
    fn opaque_check(&mut self, t: &Ty, span: Span) {
        if let Some(what) = self.opaque_part(t, self.idx.walk().top()) {
            let msg = format!(
                "raw storage of `{t}` would expose {what}, which `unsafe` code must never forge or copy"
            );
            self.err(Rule::UnsafeOpaque, span, msg);
        }
    }

    /// The first part of `t` raw storage must not expose, by what it is. A pointer or borrow
    /// in raw storage is an address: only what it points to by value is its own.
    pub(super) fn opaque_part(&self, t: &Ty, seen: Seen<'_>) -> Option<&'static str> {
        match t {
            Ty::Cont(..) | Ty::Queue(..) | Ty::NewQueue => Some("a continuation"),
            Ty::Slots(..) | Ty::NewSlots => Some("a continuation table"),
            Ty::Owner(..) => Some("a region owner"),
            Ty::Fn(..) => Some("a closure"),
            Ty::Boxed(_, i)
            | Ty::Rc(_, _, i)
            | Ty::Mutex(i)
            | Ty::Atomic(i)
            | Ty::Array(_, i) => {
                self.opaque_part(i, seen)
            }
            Ty::Named(n, _, args) => {
                // Each instance once: `P<F>` may hold `W<Int>` and `W<F>`.
                let key = self.idx.seen_key(n, None, args);
                seen.visit(Query::Opaque, t, key, None, || {
                    let fields = self.idx.fields_at(n, args).unwrap_or_default();
                    fields.iter().find_map(|f| self.opaque_part(f, seen))
                })
            }
            plain_ty!()
            | Ty::Fd
            | Ty::Group
            | Ty::Mem(_)
            | Ty::Answer(_)
            | Ty::Param(_)
            | Ty::Borrow(..)
            | Ty::RRef(..)
            | Ty::Ptr(..)
            | Ty::Slice(..)
            | Ty::Gen(..)
            // A `dyn` box is a pointer to its environment, which it owns, as a `Box` its value.
            | Ty::Dyn(..) => None,
        }
    }
}
