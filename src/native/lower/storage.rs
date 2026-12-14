//! Storage (research/alloc-storage.md, decision 638): every allocation calls its
//! `Alloc`'s `alloc` with the value's `Layout` and places the value at the block it returns, and
//! every reclaim calls `free(block)` with the block's address and size (decisions 653, 668). The
//! root's ops are the heap (`weir_rt_heap_alloc`, the only caller), an arena's bump in its
//! chunks, and a user handler's run its clauses, whose block must fit the request (`fitted`). A
//! region owner holds its backing as a `(fn, env)` pair (rt.c `WeirBacking`): the root's, an
//! arena's, or a trampoline into a user handler's clauses (`UnitKey::Backing`).

use super::*;
use crate::prelude::{REPLACED_BLOCK, UNFIT_BLOCK};

/// The prelude's `Layout { size, align }`.
const LAYOUT: &str = "Layout";
/// The largest root `realloc_raw` that moves the block itself (`alloc`, copy, `free`) instead
/// of calling `realloc`: a page (decision 1422).
const HEAP_REALLOC_COPY_MAX: usize = 4096;

/// The bytes from an `Rc` cell's start to its payload's, for a payload aligned to `align`: the
/// header (`RC_HDR` bytes, `WeirRcHdr`), padded in front so it ends where the payload starts
/// (rt.c finds the header just below the payload). The interpreter's `RcAlloced` layout agrees.
pub(super) fn rc_payload_offset(align: usize) -> usize {
    align.max(RC_HDR)
}

impl<'a, 'p> LowerCtx<'a, 'p> {
    /// The MIR struct of the prelude's `Layout`.
    fn layout_struct(&mut self) -> Res<LayoutId> {
        let decl = (self.idx.struct_decl(LAYOUT))
            .ok_or_else(|| "the prelude declares no `Layout`".to_string())?;
        self.ensure_struct_layout(decl, &[])
    }
}

impl<'c, 'a, 'p> FnBuilder<'c, 'a, 'p> {
    /// A `Layout { size, align }` value (both `usize` operands).
    pub(super) fn layout_value(&mut self, size: Operand, align: Operand) -> Res<Operand> {
        let l = MirTy::Struct(self.cx.layout_struct()?);
        Ok(self.temp(l, Rvalue::Aggregate(vec![size, align])))
    }

    /// The `size` and `align` fields of `Layout` operand `l`.
    fn layout_fields(&mut self, l: Operand) -> Res<(Operand, Operand)> {
        let lty = MirTy::Struct(self.cx.layout_struct()?);
        let base = match l {
            Operand::Place(p) => p,
            other => Place::local(self.temp_local(lty, Rvalue::Use(other)), lty),
        };
        let usize_ty = MirTy::Fixed(IntTy::Usize);
        let field = |i| Operand::Place(base.clone().project(PlaceElem::Field(i, usize_ty)));
        Ok((field(0), field(1)))
    }

    /// A block `Mem { ptr, size }`.
    pub(super) fn mem_value(&mut self, ptr: Operand, size: Operand) -> Res<Operand> {
        Ok(self.temp(
            MirTy::Struct(LayoutId::MEM),
            Rvalue::Aggregate(vec![ptr, size]),
        ))
    }

    /// The address and size of block operand `m`.
    pub(super) fn mem_fields(&mut self, m: Operand) -> (Operand, Operand) {
        let mty = MirTy::Struct(LayoutId::MEM);
        let base = match m {
            Operand::Place(p) => p,
            other => Place::local(self.temp_local(mty, Rvalue::Use(other)), mty),
        };
        let ptr = base.clone().project(PlaceElem::Field(0, MirTy::Ptr));
        let size = base.project(PlaceElem::Field(1, MirTy::Fixed(IntTy::Usize)));
        (Operand::Place(ptr), Operand::Place(size))
    }

    /// The address of block `m`, which a handler's `alloc` clause returned for a request of
    /// `size` bytes aligned to `align`: it holds at least `size` bytes at an `align`-aligned
    /// address, else the process halts (decision 668).
    pub(super) fn fitted(&mut self, m: Operand, size: Operand, align: Operand) -> Res<Operand> {
        let (ptr, have) = self.mem_fields(m);
        let ptr = self.temp(MirTy::Ptr, Rvalue::Use(ptr));
        let big = self.temp(MirTy::Bool, Rvalue::Binary(BinOp::Ge, have, size));
        let usize_ty = MirTy::Fixed(IntTy::Usize);
        let (aligned_bb, ok_bb, unfit_bb) = (self.new_block(), self.new_block(), self.new_block());
        self.branch_hint(big, aligned_bb, unfit_bb, BranchHint::ElseCold);
        self.cur = Some(aligned_bb);
        let pad = self.temp(usize_ty, Rvalue::PtrAlignOffset(ptr.clone(), align));
        let zero = Operand::Fixed(IntTy::Usize, 0);
        let aligned = self.temp(MirTy::Bool, Rvalue::Binary(BinOp::Eq, pad, zero));
        self.branch_hint(aligned, ok_bb, unfit_bb, BranchHint::ElseCold);
        self.cur = Some(unfit_bb);
        self.terminate(Terminator::Halt(Operand::Str(UNFIT_BLOCK.into())));
        self.cur = Some(ok_bb);
        Ok(ptr)
    }

    /// The layout of a value of `ty` (MIR type `mty`) as native code lays it out, which must be
    /// the interpreter's (`Index::layout`): the layout a clause is handed is the bytes written.
    /// Checked in every build, so every native differential checks it across its programs.
    pub(super) fn value_layout(&self, ty: &Ty, mty: &MirTy) -> (usize, usize) {
        let l = self.cx.layouts.type_layout(*mty);
        assert_eq!(
            self.cx.idx.layout(ty),
            l,
            "the interpreter's layout of `{ty}` is not native code's (`{mty:?}`)"
        );
        l
    }

    /// An `Rc` cell's layout for payload `ty`: its header (`WeirRcHdr`), padded in front to the
    /// payload's alignment (`rc_payload_offset`), then the payload.
    pub(super) fn rc_cell_layout(&self, ty: &Ty, mty: &MirTy) -> (usize, usize) {
        let (size, align) = self.value_layout(ty, mty);
        (rc_payload_offset(align) + size, align.max(8))
    }

    /// The arena an allocation in region `reg` under capability `cid` (operand `cptr`) bumps in,
    /// for registering what its release destroys.
    pub(super) fn arena_operand_for(
        &mut self,
        cid: &CapId,
        cptr: &Operand,
        reg: &str,
    ) -> Res<Operand> {
        Ok(match cid {
            CapId::ArenaAlloc(_) => cptr.clone(),
            _ => match self.arena_places.get(reg).cloned() {
                Some(ap) => self.addr_of_place(ap),
                None => self.backing_arena(cid, cptr.clone())?,
            },
        })
    }

    /// `emit_alloc_storage` for a `new`, `rc` or `dyn` whose owned values `owned` (a `new`'s or
    /// `rc`'s value, a `dyn` box's captured boxes) are built: an aborting allocation destroys
    /// them before the unwind leaves (R-Edge clause 11).
    pub(super) fn emit_alloc_of(
        &mut self,
        cid: &CapId,
        cptr: &Operand,
        (size, align): (usize, usize),
        owned: &[(LocalId, &Ty)],
        span: Span,
    ) -> Res<Option<Operand>> {
        let depth = self.guards.len();
        for &(val, ty) in owned {
            if self.destroy_runs(ty, None) {
                let g = UnwindGuard::Destroy(val, ty.clone(), span);
                self.guards.push((g, self.scopes.len() - 1));
            }
        }
        let size = Operand::Fixed(IntTy::Usize, size as i128);
        let align = Operand::Fixed(IntTy::Usize, align as i128);
        let r = self.emit_alloc_storage(cid, cptr, size, align, span);
        self.guards.truncate(depth);
        r
    }

    /// `alloc(Layout { size, align })` of allocator `cid` (operand `cptr`): the storage's
    /// address, aligned to `align`, or `None` where the allocation aborts here. A static `size`
    /// and `align` bump an arena inline.
    pub(super) fn emit_alloc_storage(
        &mut self,
        cid: &CapId,
        cptr: &Operand,
        size: Operand,
        align: Operand,
        span: Span,
    ) -> Res<Option<Operand>> {
        self.note_alloc("alloc", cid, span);
        let rv = match (cid, &size, &align) {
            (CapId::Root(RootEffect::Alloc), Operand::Fixed(_, n), Operand::Fixed(_, a)) => {
                Rvalue::HeapAlloc {
                    size: *n as usize,
                    align: *a as usize,
                }
            }
            (CapId::Root(RootEffect::Alloc), ..) => Rvalue::HeapAllocBytes { bytes: size, align },
            (CapId::ArenaAlloc(_), Operand::Fixed(_, n), Operand::Fixed(_, a)) => {
                Rvalue::ArenaAlloc {
                    arena: cptr.clone(),
                    size: *n as usize,
                    align: *a as usize,
                }
            }
            (CapId::ArenaAlloc(_), ..) => Rvalue::ArenaAllocBytes {
                arena: cptr.clone(),
                bytes: size,
                align,
            },
            (CapId::PoolAlloc(_), ..) => {
                let args = vec![cptr.clone(), size, align];
                let node = self.rt_value(MirTy::Ptr, RtFn::PoolBox, args);
                return Ok(Some(node));
            }
            (CapId::User(inst), ..) => {
                let l = self.layout_value(size.clone(), align.clone())?;
                let Some(m) = self.invoke_user_op(inst, ALLOC_OP, cptr.clone(), vec![l], span)?
                else {
                    return Ok(None);
                };
                return self.fitted(m, size, align).map(Some);
            }
            _ => {
                return Err(outside(
                    format_args!("allocation through `{}`", cid.effect()),
                    span,
                ));
            }
        };
        Ok(Some(self.temp(MirTy::Ptr, rv)))
    }

    /// `free(block)` through `fcid` (operand `fptr`) of the `size` bytes at `ptr`: the root's
    /// releases the heap block, an owner's nothing (its storage goes at its release), a user
    /// handler's runs its clause on the block (decision 668).
    pub(super) fn emit_free_cap(
        &mut self,
        fcid: &CapId,
        fptr: Operand,
        (ptr, size): (Operand, Operand),
        span: Span,
    ) -> Res<()> {
        match fcid {
            CapId::ArenaFree(_) | CapId::ArenaAlloc(_) | CapId::PoolAlloc(_) => {}
            CapId::Root(_) => {
                self.note_alloc("free", fcid, span);
                self.rt(None, RtFn::HeapFree, vec![ptr]);
            }
            CapId::User(inst) => {
                self.note_alloc("free", fcid, span);
                let m = self.mem_value(ptr, size)?;
                self.invoke_user_op(inst, FREE_OP, fptr, vec![m], span)?;
            }
            CapId::Opaque(_) => {
                return Err(format!("`{fcid:?}` is no `Free` capability").into());
            }
        }
        Ok(())
    }

    /// `resize(block, Layout { size: n, align })` a clause performs through `cid` (operand
    /// `cptr`), `block` the `&mut Mem` it borrows: the root and an owner leave the block as it
    /// is (an arena grows its newest block only when handed its old size, `resize_raw` on the
    /// arena itself; decision 653), a user handler runs its clause.
    fn emit_resize(
        &mut self,
        cid: &CapId,
        cptr: Operand,
        block: Operand,
        (n, align): (Operand, Operand),
        span: Span,
    ) -> Res<Option<Operand>> {
        match cid {
            CapId::Root(RootEffect::Alloc) | CapId::ArenaAlloc(_) | CapId::PoolAlloc(_) => {
                Ok(Some(Operand::Unit))
            }
            CapId::User(inst) => {
                self.note_alloc("resize", cid, span);
                let l = self.layout_value(n, align)?;
                self.invoke_user_op(inst, RESIZE_OP, cptr, vec![block, l], span)
            }
            _ => Err(outside(
                format_args!("`resize` through `{}`", cid.effect()),
                span,
            )),
        }
    }

    /// `resize_raw`'s resize through `cid` (operand `cptr`) of the `old` bytes at `ptr` to `n`
    /// bytes aligned to `align`: whether the allocation now fits in place. An arena grows its
    /// newest block (rt.c `weir_rt_arena_resize`); otherwise the block, lent to `resize` in a
    /// slot of its own, is read back after it: a block at another address halts, as the clause
    /// took the allocation's storage away, and the allocation fits when the block holds `n`
    /// bytes (decision 668).
    pub(super) fn emit_resize_raw(
        &mut self,
        cid: &CapId,
        cptr: Operand,
        (ptr, old): (Operand, Operand),
        (n, align): (Operand, Operand),
        span: Span,
    ) -> Res<Option<Operand>> {
        if let CapId::ArenaAlloc(_) = cid {
            self.note_alloc("resize", cid, span);
            let ok = self.new_local(MirTy::Bool);
            self.rt(
                Some(Place::local(ok, MirTy::Bool)),
                RtFn::ArenaResize,
                vec![cptr, ptr, old, n],
            );
            return Ok(Some(Operand::local(ok, MirTy::Bool)));
        }
        let ptr = self.temp(MirTy::Ptr, Rvalue::Use(ptr));
        let mty = MirTy::Struct(LayoutId::MEM);
        let rv = Rvalue::Aggregate(vec![ptr.clone(), old]);
        let slot = Place::local(self.temp_local(mty, rv), mty);
        let to = n.clone();
        let block = Operand::Addr(slot.clone());
        if self
            .emit_resize(cid, cptr, block, (n, align), span)?
            .is_none()
        {
            return Ok(None);
        }
        let (now, size) = self.mem_fields(Operand::Place(slot));
        let same = self.temp(MirTy::Bool, Rvalue::Binary(BinOp::Eq, now, ptr));
        let (kept_bb, replaced_bb) = (self.new_block(), self.new_block());
        self.branch_hint(same, kept_bb, replaced_bb, BranchHint::ElseCold);
        self.cur = Some(replaced_bb);
        self.terminate(Terminator::Halt(Operand::Str(REPLACED_BLOCK.into())));
        self.cur = Some(kept_bb);
        let grown = Rvalue::Binary(BinOp::Ge, size, to);
        Ok(Some(self.temp(MirTy::Bool, grown)))
    }

    /// `realloc_raw` through `cid` (operand `cptr`) of the `old` bytes at `ptr` to `n` bytes
    /// aligned to `align`: the address the allocation is at now (decision 1241). The root
    /// `realloc`s (`weir_rt_heap_realloc`, one allocation) a block of more than
    /// `HEAP_REALLOC_COPY_MAX` bytes and moves a smaller one; any other allocator runs
    /// `resize_raw`'s resize and moves the block where it did not grow. `None` where the
    /// `alloc` aborts here.
    pub(super) fn emit_realloc_raw(
        &mut self,
        cid: &CapId,
        cptr: Operand,
        (ptr, old): (Operand, Operand),
        (n, align): (Operand, usize),
        span: Span,
    ) -> Res<Option<Operand>> {
        let ptr = self.temp(MirTy::Ptr, Rvalue::Use(ptr));
        let root = matches!(cid, CapId::Root(RootEffect::Alloc));
        let cond = if root {
            // glibc's `realloc` of a small block costs more than the `malloc`, copy and `free`
            // it would replace (tcache), and its in-place growth saves only a small copy
            // (decision 1422).
            let max = Operand::Fixed(IntTy::Usize, HEAP_REALLOC_COPY_MAX as i128);
            let big = Rvalue::Binary(BinOp::Gt, n.clone(), max);
            self.temp(MirTy::Bool, big)
        } else {
            let a = Operand::Fixed(IntTy::Usize, align as i128);
            let parts = (ptr.clone(), old.clone());
            let Some(grown) =
                self.emit_resize_raw(cid, cptr.clone(), parts, (n.clone(), a), span)?
            else {
                return Ok(None);
            };
            grown
        };
        let out = Place::local(self.new_local(MirTy::Ptr), MirTy::Ptr);
        let (kept_bb, moved_bb, join_bb) = (self.new_block(), self.new_block(), self.new_block());
        self.branch(cond, kept_bb, moved_bb);
        self.cur = Some(kept_bb);
        let kept = if root {
            self.note_alloc("resize", cid, span);
            let a = Operand::Fixed(IntTy::Usize, align as i128);
            let args = vec![ptr.clone(), old.clone(), n.clone(), a];
            self.rt_value(MirTy::Ptr, RtFn::HeapRealloc, args)
        } else {
            ptr.clone()
        };
        self.assign(out.clone(), Rvalue::Use(kept));
        self.terminate(Terminator::Goto(join_bb));
        self.cur = Some(moved_bb);
        let a = Operand::Fixed(IntTy::Usize, align as i128);
        if let Some(q) = self.emit_alloc_storage(cid, &cptr, n.clone(), a, span)? {
            let usize_ty = MirTy::Fixed(IntTy::Usize);
            let len = Place::local(self.new_local(usize_ty), usize_ty);
            self.assign(len.clone(), Rvalue::Use(old.clone()));
            let shrinks = Rvalue::Binary(BinOp::Lt, n.clone(), old.clone());
            let shrinks = self.temp(MirTy::Bool, shrinks);
            let (shrink_bb, copy_bb) = (self.new_block(), self.new_block());
            self.branch(shrinks, shrink_bb, copy_bb);
            self.cur = Some(shrink_bb);
            self.assign(len.clone(), Rvalue::Use(n));
            self.terminate(Terminator::Goto(copy_bb));
            self.cur = Some(copy_bb);
            self.push_stmt(MirStmt::MemMove {
                dst: q.clone(),
                src: ptr.clone(),
                len: Operand::Place(len),
                elem: None,
                disjoint: false,
            });
            self.emit_free_cap(cid, cptr, (ptr, old), span)?;
            self.assign(out.clone(), Rvalue::Use(q));
            self.terminate(Terminator::Goto(join_bb));
        }
        self.cur = Some(join_bb);
        Ok(Some(Operand::Place(out)))
    }

    /// An explicit `alloc`, `free` or `resize` perform on the root's or an arena's allocator,
    /// whose arguments are lowered (`args`) and whose result type is `ret`.
    pub(super) fn lower_storage_op(
        &mut self,
        cid: &CapId,
        cptr: Operand,
        op: &str,
        mut args: Vec<Operand>,
        ret: Ty,
        span: Span,
    ) -> Res<(Option<Operand>, Ty)> {
        match (op, args.len()) {
            (ALLOC_OP, 1) => {
                // Aligned as the layout asks, as the interpreter's blocks are (decision 3870).
                let (size, align) = self.layout_fields(args.remove(0))?;
                let Some(p) = self.emit_alloc_storage(cid, &cptr, size.clone(), align, span)?
                else {
                    return Ok((None, ret));
                };
                Ok((Some(self.mem_value(p, size)?), ret))
            }
            (FREE_OP, 1) => {
                let m = args.pop().expect("one argument");
                let block = self.mem_fields(m);
                self.emit_free_cap(cid, cptr, block, span)?;
                Ok((Some(Operand::Unit), Ty::Unit))
            }
            (RESIZE_OP, 2) => {
                let l = args.pop().expect("two arguments");
                let p = args.pop().expect("two arguments");
                let parts = self.layout_fields(l)?;
                Ok((self.emit_resize(cid, cptr, p, parts, span)?, Ty::Unit))
            }
            _ => Err(outside(format_args!("`{}.{op}`", cid.effect()), span)),
        }
    }

    /// The `(fn, env)` backing pair of an owner made over allocator `cid` (operand `cptr`).
    pub(super) fn backing_pair(
        &mut self,
        cid: &CapId,
        cptr: &Operand,
        span: Span,
    ) -> Res<(Operand, Operand)> {
        Ok(match cid {
            CapId::Root(RootEffect::Alloc) => {
                (Operand::RtAddr(RtFn::RootBacking), Operand::NullPtr)
            }
            CapId::ArenaAlloc(_) => (Operand::RtAddr(RtFn::ArenaBacking), cptr.clone()),
            CapId::PoolAlloc(_) => (Operand::RtAddr(RtFn::PoolBacking), cptr.clone()),
            CapId::User(inst) => {
                let inst = inst.clone();
                let sym = self.cx.backing_trampoline(&inst, span)?;
                (Operand::FnAddr(sym), cptr.clone())
            }
            _ => {
                return Err(outside(
                    format_args!("an owner over `{}`", cid.effect()),
                    span,
                ));
            }
        })
    }

    /// `arena[c]()`, `tracked_arena[c]()` or `pool[c]()`: an empty region owner of class `cls`
    /// over its backing `c`.
    pub(super) fn lower_region_owner(
        &mut self,
        b: Builtin,
        cls: RegionClass,
        caps: &'p [CapArg],
        span: Span,
    ) -> ExprRes {
        let cap = caps
            .first()
            .ok_or_else(|| outside(format_args!("`{}` names no backing", b.name()), span))?;
        let (cid, cptr) = self.resolve_cap_arg(cap)?;
        let (func, env) = self.backing_pair(&cid, &cptr, span)?;
        let rid = self.fresh_region(b.name());
        let (mty, init) = if cls == RegionClass::Pool {
            (MirTy::Pool, RtFn::PoolInit)
        } else {
            (MirTy::Arena, RtFn::ArenaInit)
        };
        let dst = self.new_local(mty);
        let place = Place::local(dst, mty);
        self.rt(None, init, vec![Operand::Addr(place.clone()), func, env]);
        if cls == RegionClass::Pool {
            self.pool_places.insert(rid.clone(), place.clone());
            self.pool_temps.insert(dst);
            self.cx.pool_backings.insert(rid.clone(), cid);
        } else {
            self.arena_places.insert(rid.clone(), place.clone());
        }
        Ok(Lowered {
            op: Some(Operand::Place(place)),
            ty: Ty::Owner(cls, None, Vec::new()),
            region_id: Some(rid),
            closure: None,
        })
    }

    /// Loads a value of `mt` from `p` into a fresh local. Scalars load directly; other values
    /// copy their bytes (a `Bytes[n]` copies exactly `n`).
    pub(super) fn raw_load(&mut self, p: Operand, mt: &MirTy) -> LocalId {
        let local = self.new_local(*mt);
        match mt {
            MirTy::Unit
            | MirTy::Int
            | MirTy::Fixed(_)
            | MirTy::Float(_)
            | MirTy::Simd(..)
            | MirTy::Mask(..)
            | MirTy::Bool
            | MirTy::Ptr => {
                let rv = Rvalue::PtrLoad(*mt, p);
                self.assign(Place::local(local, *mt), rv);
            }
            _ => {
                let one = Operand::Fixed(IntTy::Usize, 1);
                let len = self.temp(
                    MirTy::Fixed(IntTy::Usize),
                    Rvalue::SizeOf {
                        ty: *mt,
                        count: one,
                    },
                );
                let dst = self.addr_of_place(Place::local(local, *mt));
                self.push_stmt(MirStmt::MemMove {
                    dst,
                    src: p,
                    len,
                    elem: None,
                    disjoint: false,
                });
            }
        }
        local
    }
    /// The shared `&Bytes` view of the `len` bytes at `ptr`: a `b"…"` literal's read-only
    /// global, or a `Str`'s data (`str_bytes`), which nothing writes (decision 4298).
    pub(super) fn shared_view(&mut self, ptr: Operand, len: Operand) -> Lowered {
        let view = self.temp(
            MirTy::Struct(LayoutId::VIEW),
            Rvalue::Aggregate(vec![ptr, len]),
        );
        Lowered::of(
            Some(view),
            Ty::Borrow(Mutability::Shared, Box::new(Ty::Bytes(None)), None),
        )
    }

    /// Unsizes a thin `&Bytes[n]` argument to the `bytes.view` that a `&Bytes` parameter takes.
    /// Other argument types pass through unchanged.
    pub(super) fn coerce_bytes_view(&mut self, op: Operand, from: &Ty, to: &Ty) -> Operand {
        let (Ty::Borrow(_, fi, _), Ty::Borrow(_, ti, _)) = (from, to) else {
            return op;
        };
        let (Ty::Bytes(Some(n)), Ty::Bytes(None)) = (&**fi, &**ti) else {
            return op;
        };
        let n = i128::from(n.known());
        self.temp(
            MirTy::Struct(LayoutId::VIEW),
            Rvalue::Aggregate(vec![op, Operand::Fixed(IntTy::Usize, n)]),
        )
    }

    /// Splits a `bytes.view` operand into its address and length fields.
    pub(super) fn view_parts(&mut self, op: Operand) -> (Operand, Operand) {
        let view_ty = MirTy::Struct(LayoutId::VIEW);
        let base = match op {
            Operand::Place(p) => p,
            other => {
                let t = self.new_local(view_ty);
                let p = Place::local(t, view_ty);
                self.assign(p.clone(), Rvalue::Use(other));
                p
            }
        };
        let mut ptr = base.clone();
        ptr.proj.push(PlaceElem::Field(0, MirTy::Ptr));
        ptr.ty = MirTy::Ptr;
        let mut len = base;
        len.proj
            .push(PlaceElem::Field(1, MirTy::Fixed(IntTy::Usize)));
        len.ty = MirTy::Fixed(IntTy::Usize);
        (Operand::Place(ptr), Operand::Place(len))
    }

    /// The arena an arena-backed user `Alloc` handler or pool at `ptr` allocates from: its
    /// frame's capability field or its backing's environment, followed to the region's own
    /// `Alloc` (`LowerCtx::backing_path`).
    pub(super) fn backing_arena(&mut self, cid: &CapId, ptr: Operand) -> Res<Operand> {
        let (path, _) = self.cx.backing_path(cid)?;
        let mut cur = ptr;
        for hop in path {
            cur = match hop {
                Hop::Field(frame, fi) => {
                    let h = self.temp_local(MirTy::Ptr, Rvalue::Use(cur));
                    let f = self.struct_ptr_field(h, frame, fi);
                    self.temp(MirTy::Ptr, Rvalue::Use(Operand::Place(f)))
                }
                Hop::PoolEnv => self.rt_value(MirTy::Ptr, RtFn::PoolEnv, vec![cur]),
            };
        }
        Ok(cur)
    }

    /// The byte length of a `Str`, stored in the eight bytes before its data.
    pub(super) fn str_len_op(&mut self, s: Operand) -> Operand {
        let header = self.temp(
            MirTy::Ptr,
            Rvalue::PtrAdd(s, Operand::Fixed(IntTy::I64, -8)),
        );
        self.temp(
            MirTy::Fixed(IntTy::Usize),
            Rvalue::PtrLoad(MirTy::Fixed(IntTy::Usize), header),
        )
    }
}
