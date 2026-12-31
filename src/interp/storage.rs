//! Storage (design decision 52, research/alloc-storage.md §2.3): the blocks an `alloc` hands out,
//! the leases typed allocations hold on them, the root's `alloc`/`free`/`resize`, and a region
//! owner's chunks, pool nodes and slot table, which it takes through its backing capability.
//!
//! A *block* is a raw allocation of `u8` slots, materialised when written. A `Mem` is `size`
//! bytes of one, checked where it is made (`mem_from_ptr`'s range, the root's and an owner's
//! own blocks). A typed allocation placed on one holds a *lease* `(block, offset, size, align)`:
//! a handler's block must fit the request, else the run halts (decision 668), and the `raw`
//! monitor checks the block live and overlapping no live lease. Values still live in their
//! objects; a lease records where native code puts them.
//!
//! Addresses (decision 3871): a block's base is modelled at exactly the alignment native code
//! guarantees it, `g`, and no more: at address `g` itself, so `g`-aligned and as misaligned as
//! can be for every larger power of two up to 2^29 (Rust's and Zig's alignment cap). A root block
//! of `Layout { size, align }` has `g = max(align, 16)` (`malloc`'s 16, `posix_memalign` past it);
//! an `Array[n] u8` local 16 (its `alloca`, `byval` copy or frame field); a box's bytes their
//! lease's address; any other byte array 1. As Miri's `-Zmiri-symbolic-alignment-check` counts only the
//! alignment an allocation asked for, `ptr_align_offset` and the fit test never answer
//! "aligned" where native code may not be, and pad the most native code could need.

use super::*;
use crate::prelude::{REPLACED_BLOCK, UNFIT_BLOCK};

/// An arena chunk's header (`WeirChunk` in rt.c: next, size and alignment), before its first
/// allocation.
const CHUNK_HDR: usize = 16;
/// The most an arena raises its chunk alignment to (rt.c `CHUNK_ALIGN_CAP`): 128, so a
/// `CachePadded` bumps (decision 3876); a request aligned past it takes a dedicated chunk.
const CHUNK_ALIGN_CAP: usize = 128;
/// What native code aligns a block to whatever it asks: glibc's `malloc` (rt.c `MALLOC_ALIGN`),
/// and an arena's first chunk.
const MIN_BLOCK_ALIGN: usize = 16;
/// An `Array[n] u8` local's alignment (native `mir::BYTES_ALIGN`, decision 12554).
const BYTES_ALIGN: usize = 16;
const CHUNK_MIN_LOG: u32 = 12;
const CHUNK_MAX_LOG: u32 = 20;
/// A pool slot table's entry (`WeirPoolSlot` in rt.c: generation, quarantine flag, node, the
/// node's layout, its glue kind and two list links).
pub(super) const POOL_SLOT_BYTES: usize = 40;
/// A pool's first slot table.
pub(super) const POOL_FIRST_SLOTS: usize = 16;
/// A tracked arena's destructor-list node (`WeirDropNode` in rt.c), bumped in the arena after
/// each `alloc_ref`'d value.
pub(super) const TRACK_NODE: (usize, usize) = (40, 8);

/// The bytes an owner bumps for an allocation of `size`, or keeps for a block `resize` shrinks to
/// `size`: a multiple of 8, at least 8, as native `ArenaAlloc` and rt.c's resize round. An
/// allocation of no bytes bumps nothing (`owner_alloc`).
pub(super) fn bump_size(size: usize) -> usize {
    size.max(8).next_multiple_of(8)
}

/// The size of the chunk an arena whose newest chunk is `prev` bytes (0: none) takes for a
/// request of `bytes`, header included: rt.c's `chunk_take` policy, so both agree.
fn chunk_size(prev: usize, bytes: usize) -> usize {
    let mut cls = if prev == 0 {
        CHUNK_MIN_LOG
    } else {
        (usize::BITS - 1 - prev.leading_zeros() + 1).min(CHUNK_MAX_LOG)
    };
    while cls < CHUNK_MAX_LOG && (1usize << cls) < bytes {
        cls += 1;
    }
    (1usize << cls).max(bytes)
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// A `Layout { size, align }` value.
    pub(super) fn layout_value(&mut self, (size, align): (usize, usize)) -> R<Value<'p>> {
        let Some(s) = self.idx.struct_decl("Layout") else {
            return ill("the prelude declares no `Layout`");
        };
        let u = |n: usize| Value::Fixed(IntTy::Usize, n as i128);
        let slots: Rc<[usize]> = Rc::from([0usize, 1]);
        Ok(Value::Obj(self.struct_obj(
            s,
            Vec::new(),
            slots,
            vec![u(size), u(align)],
        )))
    }

    /// The `(size, align)` a `Layout` value holds.
    pub(super) fn layout_of_value(&self, v: &Value<'p>) -> R<(usize, usize)> {
        let Value::Obj(o) = v else {
            return ill("an allocator op takes a `Layout`");
        };
        let field = |i: usize| match self.objs[*o].fields.get(i) {
            Some(Some(Value::Fixed(_, n))) => usize::try_from(*n).ok(),
            Some(Some(Value::Int(n))) => usize::try_from(*n).ok(),
            _ => None,
        };
        match (field(0), field(1)) {
            (Some(s), Some(a)) => Ok((s, a)),
            _ => ill("a `Layout` with no size or alignment"),
        }
    }

    /// The canonical layout of type `ty` (`Index::layout`).
    pub(super) fn ty_layout(&self, ty: &Ty) -> (usize, usize) {
        self.idx.layout(ty)
    }

    /// The layout of what value `v` is, read off its object's declaration where it has one.
    pub(super) fn value_layout(&self, v: &Value<'p>) -> (usize, usize) {
        let n = match v {
            Value::Unit | Value::Bool(_) => 1,
            Value::Char(_) => 4,
            Value::Simd(lane, xs) => xs.len() * lane.bytes() as usize,
            Value::Mask(lane, m) => m.len() * lane.bytes() as usize,
            Value::Float(ft, _) => (ft.bits() / 8) as usize,
            Value::Fixed(it, _) => (it.bits() / 8) as usize,
            // A box is its pointer (`Index::layout` of `Ty::Boxed`), whatever it points at.
            Value::Obj(o) if self.objs[*o].boxed => 8,
            Value::Obj(o) => {
                let obj = &self.objs[*o];
                return match obj.kind {
                    ObjKind::Struct(_) | ObjKind::Variant(..) => {
                        let name = obj.kind.name().into();
                        self.ty_layout(&Ty::Named(name, None, obj.targs.clone()))
                    }
                    // `Index::layout` of `Array[n] T`: `n` elements of `T`'s layout.
                    ObjKind::Array(size, align, _) => (size * obj.arity(), align),
                    ObjKind::Cell => match obj.fields.first() {
                        Some(Some(inner)) => self.value_layout(inner),
                        _ => (8, 8),
                    },
                    ObjKind::Rc(_) | ObjKind::Dyn => (8, 8),
                };
            }
            Value::Closure(_) | Value::Waker(..) | Value::Queue(_) | Value::Slots(_) => {
                return (16, 8);
            }
            Value::Owner(r) => {
                return match self.regions[*r].class {
                    Some(RegionClass::Pool) => crate::layout::POOL,
                    _ => crate::layout::ARENA,
                };
            }
            Value::Int(_)
            | Value::Str(_)
            | Value::Ref(..)
            | Value::Rc(_)
            | Value::Cont(_)
            | Value::Atomic(_)
            | Value::Mutex(_)
            | Value::Gen(..)
            | Value::Fd(_)
            | Value::Group(..)
            | Value::Ptr { .. }
            | Value::Mem { .. }
            | Value::Uninit(_) => 8,
        };
        (n, n)
    }

    /// A storage block of `len` bytes in region `region`. It is not counted against
    /// `MAX_MEMORY`: the values placed in it are, as objects, and a block is only its length
    /// and the slots of it written (`RawAlloc`).
    pub(super) fn new_block(&mut self, region: Id, len: usize, over: Over) -> R<Id> {
        self.pay_bytes(len)?;
        let b = self.raw.push(RawAlloc::block(region, len, over));
        self.regions[region].add_raw(b);
        Ok(b)
    }

    /// The modelled address of block `b`'s first byte (the module's address model): what
    /// alignment is relative to.
    pub(super) fn block_addr(&self, b: Id) -> usize {
        self.block_base(b)
    }

    fn block_base(&self, b: Id) -> usize {
        match self.raw[b].block.as_ref().map(|k| k.over) {
            Some(Over::Root(at) | Over::Bytes(_, _, at)) => at,
            Some(Over::Lease(l)) => self.block_base(l.block) + l.off,
            None => 0,
        }
    }

    /// The modelled address of byte array `o` where it is held (`home`, recorded by the view
    /// it is reached through; the module's address model): 16 for a local's or a handler state
    /// field's (its `alloca`, `byval` copy or frame field, the `with` frame's field:
    /// `Layouts::bytes_blob`), else 1 (a field of a struct, nested in a state field, behind a
    /// `Ref`, or static bytes: native code guarantees no more than the type's alignment there).
    pub(super) fn bytes_base_at(&self, o: Id) -> usize {
        match self.home(o) {
            Some(q) => match (&q.root, q.path.as_slice()) {
                (Root::Cell(_), []) | (Root::Inst(_), [PathStep::Field(_)]) => BYTES_ALIGN,
                _ => 1,
            },
            None => 1,
        }
    }

    /// `bytes_base_at` of byte array `o`, recorded for the blocks later made over it
    /// (`bytes_storage`): a home that changes (the array moved while a view of it lives, which
    /// R-Loan rejects) is a write of the array for the sleep sets, as a view's read of it reads
    /// the array.
    pub(super) fn bytes_base(&mut self, o: Id) -> usize {
        let at = self.bytes_base_at(o);
        if self.bytes_homes.insert(o, at).is_some_and(|was| was != at) {
            self.objs.note_write(o);
        }
        at
    }

    /// Block `b` is storage that still exists.
    pub(super) fn block_live(&self, b: Id, what: &str) -> R<()> {
        let raw = &self.raw[b];
        let Some(k) = &raw.block else {
            return viol(
                Monitor::Raw,
                format!("{what}: a typed raw allocation is not storage"),
            );
        };
        if raw.freed {
            return viol(Monitor::Raw, format!("{what}: freed storage"));
        }
        match k.over {
            Over::Bytes(o, ..) => self.check_obj(o),
            Over::Lease(l) => self.block_live(l.block, what),
            Over::Root(_) => Ok(()),
        }
    }

    /// The `raw` monitor's placement check: the storage at slot `index` of block `b` is a live
    /// block's and lent to nothing live; it is lent from here on. Its extent and alignment were
    /// checked where its `Mem` was made and where it became storage (`fitted`).
    pub(super) fn lease(
        &mut self,
        (b, index): (Id, usize),
        (size, align): (usize, usize),
    ) -> R<Lease> {
        self.block_live(b, "an allocation placed in")?;
        let k = self.raw[b].block.as_mut().expect("checked live");
        if k.leases
            .iter()
            .any(|&(o, s)| index < o + s && o < index + size)
        {
            return viol(
                Monitor::Raw,
                "an allocation placed on storage lent to another live allocation",
            );
        }
        k.leases.push((index, size));
        Ok(Lease {
            block: b,
            off: index,
            size,
            align: align.max(1),
        })
    }

    /// The block a handler's `alloc` clause returned (`v`) as storage for a request of
    /// `(size, align)`: at least `size` bytes at an `align`-aligned address, else the run halts
    /// (decision 668).
    pub(super) fn fitted(&self, v: &Value<'p>, (size, align): (usize, usize)) -> R<(Id, usize)> {
        let Value::Mem {
            alloc: b,
            index,
            size: have,
        } = *v
        else {
            return ill("an `alloc` returned no block");
        };
        if have < size || !(self.block_base(b) + index).is_multiple_of(align.max(1)) {
            return Err(Stop::Halt(UNFIT_BLOCK.into()));
        }
        Ok((b, index))
    }

    /// The storage an `alloc` returned (`v`), placed `at`: fitted and leased, or, in a region
    /// owner's own bump, only checked live.
    pub(super) fn place_on(&mut self, v: &Value<'p>, at: Placing) -> R<Lease> {
        if !at.owner {
            let block = self.fitted(v, at.layout)?;
            return self.lease(block, at.layout);
        }
        let Value::Mem {
            alloc: b, index, ..
        } = *v
        else {
            return ill("an `alloc` returned no block");
        };
        self.block_live(b, "an allocation placed in")?;
        Ok(Lease {
            block: b,
            off: index,
            size: at.layout.0,
            align: at.layout.1.max(1),
        })
    }

    /// After raw allocation `a`'s `resize` clause, the block it borrowed (in `cell`) is read
    /// back: a block at another address halts the run, as the clause took the allocation's
    /// storage away; otherwise the allocation now fits in `len` slots when the block holds their
    /// bytes (decision 668).
    pub(super) fn resize_kept(&mut self, a: Id, len: usize, cell: Id) -> R<bool> {
        self.cells[cell].live = false;
        let (b, index, size) = mem_block(self.cells[cell].val.take(), "resize")?;
        let Some(l) = self.raw[a].storage else {
            return ill("`resize_raw` of an allocation on no storage");
        };
        if (b, index) != (l.block, l.off) {
            return Err(Stop::Halt(REPLACED_BLOCK.into()));
        }
        Ok(size >= len.saturating_mul(self.raw[a].elem))
    }

    /// `resize_raw` succeeded: raw allocation `a` has `len` slots on storage grown or shrunk in
    /// place, leased again at its new size (a lease kept apart only by an owner is resized).
    pub(super) fn resized(&mut self, a: Id, len: usize) -> R<()> {
        let Some(l) = self.raw[a].storage else {
            return ill("`resize_raw` of an allocation on no storage");
        };
        if len > super::raw::MAX_RAW_SLOTS {
            return Err(Stop::Limit(Limit::Memory));
        }
        let size = len.saturating_mul(self.raw[a].elem);
        let leased =
            (self.raw[l.block].block.as_ref()).is_some_and(|k| k.leases.contains(&(l.off, l.size)));
        let st = if leased {
            self.end_lease(l);
            self.lease((l.block, l.off), (size, l.align))?
        } else {
            Lease { size, ..l }
        };
        let raw = &mut self.raw[a];
        raw.storage = Some(st);
        let (before, charged) = (raw.charged, len.saturating_mul(raw.elem));
        raw.charged = charged;
        raw.len = len;
        raw.slots.split_off(&len);
        self.mem = self.mem - before + charged;
        self.within_memory()
    }

    /// Lease `l` ends: its bytes may be handed out again.
    pub(super) fn end_lease(&mut self, l: Lease) {
        if let Some(k) = self.raw[l.block].block.as_mut()
            && let Some(j) = k.leases.iter().position(|&x| x == (l.off, l.size))
        {
            k.leases.swap_remove(j);
        }
    }

    /// The block `free` takes back for lease `l`: its bytes (decision 668).
    pub(super) fn lease_block(l: Lease) -> Value<'p> {
        Value::Mem {
            alloc: l.block,
            index: l.off,
            size: l.size,
        }
    }

    /// The `&mut Mem` that `resize` borrows for lease `l`'s block, and the cell it is in.
    pub(super) fn lease_block_mut(&mut self, l: Lease) -> (Value<'p>, Id) {
        let cell = self.new_cell("block", Self::lease_block(l));
        let r = Value::Ref(
            Rc::new(Place::at(Root::Cell(cell))),
            Access::unstamped(true),
        );
        (r, cell)
    }

    /// Whether raw slot `index` of block `a` is lent to a live allocation.
    pub(super) fn leased_byte(&self, a: Id, index: usize) -> bool {
        (self.raw[a].block.as_ref())
            .is_some_and(|k| k.leases.iter().any(|&(o, s)| o <= index && index < o + s))
    }

    /// The root's `Alloc`/`Free` op `op` (the run-time root's heap, or the compile-time root's
    /// `ct`): `alloc` makes a block of its own, `free` releases one, `resize` leaves it as it is.
    pub(super) fn root_storage_op(
        &mut self,
        region: Id,
        op: &str,
        args: &[Value<'p>],
    ) -> R<Value<'p>> {
        match op {
            "alloc" => {
                let layout = self.layout_of_value(&args[0])?;
                self.root_block(region, layout)
            }
            "free" => {
                let Value::Mem {
                    alloc: b, index, ..
                } = args[0]
                else {
                    return ill("`free` takes a block");
                };
                let raw = &self.raw[b];
                let root = matches!(raw.block.as_ref().map(|k| k.over), Some(Over::Root(_)));
                if !root || index != 0 || raw.region != region {
                    return viol(Monitor::Raw, "`free` of storage the root did not hand out");
                }
                if raw.freed {
                    return viol(Monitor::Raw, "`free` of storage already freed");
                }
                if raw.block.as_ref().is_some_and(|k| !k.leases.is_empty()) {
                    return viol(Monitor::Raw, "`free` of storage lent to a live allocation");
                }
                self.free_raw(b, Monitor::Raw);
                Ok(Value::Unit)
            }
            "resize" => Ok(Value::Unit),
            _ => ill(format!("the root allocator has no op `{op}`")),
        }
    }

    /// The root's `alloc` of `(size, align)` in `region`: a block of its own.
    fn root_block(&mut self, region: Id, (size, align): (usize, usize)) -> R<Value<'p>> {
        if size > MAX_MEMORY {
            return Err(Stop::Limit(Limit::Memory));
        }
        // `malloc`'s 16, else `posix_memalign`'s `align`, and no more.
        let g = align.max(MIN_BLOCK_ALIGN);
        let at = g.checked_next_power_of_two().unwrap_or(g);
        let b = self.new_block(region, size, Over::Root(at))?;
        Ok(Value::Mem {
            alloc: b,
            index: 0,
            size,
        })
    }

    /// The region of `Alloc` instance `a` when it is the root's: its `alloc` and `free` run no
    /// clause, so storage R-FrameAlloc names performs them in place (`block_take`,
    /// `frame_give`), with the perform's count, step, ambient check and `effect-row` charge
    /// (`perform_begin`) and no `Layout` object or nested driver, which nothing could observe.
    fn root_alloc_region(&self, a: Id) -> R<Option<Id>> {
        match &self.insts[a].kind {
            InstKind::Root(r) if r.effect == RootEffect::Alloc => self.inst_region(a).map(Some),
            _ => Ok(None),
        }
    }

    /// A frame R-FrameAlloc names, a chunk (`layout::FRAME_CHUNK`) taken through `Alloc`
    /// instance `a` (`block_take`) for `then`.
    pub(super) fn frame_take(&mut self, a: Id, what: &str, then: Framed<'p>) -> R<Mode<'p>> {
        self.block_take(a, crate::layout::FRAME_CHUNK, what, Took::Frame { a, then })
    }

    /// A block of `layout` through `Alloc` instance `a` for `then`, storage R-FrameAlloc names
    /// (a frame chunk, a `Slots` table's state or slot array chunk): its `alloc` runs (`nest`),
    /// so a user handler's clause and the monitors see it, as native code runs it; a block that
    /// does not fit halts, as there.
    pub(super) fn block_take(
        &mut self,
        a: Id,
        layout: (usize, usize),
        what: &str,
        then: Took<'p>,
    ) -> R<Mode<'p>> {
        self.alloc_live(a, what)?;
        if let Some(region) = self.root_alloc_region(a)? {
            self.perform_begin(a, "alloc")?;
            let mem = self.root_block(region, layout)?;
            return self.took(then, mem);
        }
        let l = self.layout_value(layout)?;
        let then = Nest::Block {
            layout,
            temp: l.clone(),
            then,
        };
        self.nest(a, vec![l], then)
    }

    /// Frame chunk `f` back through the instance it came from (`give`).
    pub(super) fn frame_give(&mut self, f: FrameChunk) -> R<()> {
        self.give(f.inst, f.mem())
    }

    /// The storage of `layout` through owner `r`'s backing (`nest`), fitted and leased for
    /// `then`: a region owner's chunk, node or table.
    fn owner_take(&mut self, r: Id, layout: (usize, usize), then: Leased<'p>) -> R<Mode<'p>> {
        let backing = self.owner_backing(r)?;
        self.backing_ran(r);
        let l = self.layout_value(layout)?;
        let then = Nest::Lease {
            r,
            layout,
            temp: l.clone(),
            then,
        };
        self.nest(backing, vec![l], then)
    }

    /// Owner `r`'s backing gave it lease `l` for `then`.
    pub(super) fn leased(&mut self, r: Id, then: Leased<'p>, l: Lease) -> R<Mode<'p>> {
        match then {
            Leased::Dedicated {
                bytes,
                first,
                size,
                bump,
                then,
            } => {
                let c = self.new_block(r, bytes, Over::Lease(l))?;
                (self.regions[r].store).add_dedicated(c, bump.is_some());
                let mem = Value::Mem {
                    alloc: c,
                    index: first,
                    size,
                };
                self.got(then, mem)
            }
            Leased::Chunk {
                chunk,
                first,
                need,
                size,
                then,
            } => {
                let c = self.new_block(r, chunk, Over::Lease(l))?;
                (self.regions[r].store).add_chunk(c, first + need, chunk);
                let mem = Value::Mem {
                    alloc: c,
                    index: first,
                    size,
                };
                self.got(then, mem)
            }
            Leased::Node(then) => self.pool_node_leased(r, l, then),
            Leased::Table { ncap, node, then } => {
                if let Some(o) = self.regions[r].store.grow_table(l, ncap) {
                    self.backing_free(r, o)?;
                }
                self.pooled(r, then, node)
            }
        }
    }

    /// Gives lease `l` back through owner `r`'s backing (`give`).
    fn backing_free(&mut self, r: Id, l: Lease) -> R<()> {
        let backing = self.owner_backing(r)?;
        self.backing_ran(r);
        self.end_lease(l);
        self.give(backing, Self::lease_block(l))
    }

    /// A `Layout` the interpreter made for an owner's own request ends with the request, so its
    /// object counts against `MAX_MEMORY` no longer than native code's two words live.
    pub(super) fn end_temporary(&mut self, v: &Value<'p>) {
        if let Value::Obj(o) = *v {
            self.end_inline(o);
        }
    }

    fn owner_backing(&self, r: Id) -> R<Id> {
        match self.regions[r].store.backing() {
            Some(i) => Ok(i),
            None => ill("a region owner without a backing allocator"),
        }
    }

    /// The alignment chunk `c` of an owner was taken at.
    fn chunk_align(&self, c: Id) -> usize {
        match self.raw[c].block.as_ref().map(|k| k.over) {
            Some(Over::Lease(l)) => l.align,
            _ => MIN_BLOCK_ALIGN,
        }
    }

    /// The chunk owner `r` bumps in: its newest, unless that is a dedicated one (aligned past
    /// `CHUNK_ALIGN_CAP`), which is newest only while the owner has no other (rt.c's
    /// `arena_bump_chunk`).
    fn bump_chunk(&self, r: Id) -> Option<Id> {
        let c = self.regions[r].store.newest()?;
        (self.chunk_align(c) <= CHUNK_ALIGN_CAP).then_some(c)
    }

    /// `alloc` of region owner `r` of `(size, align)` for `then`: a pool's is a node of its own
    /// (`pool_box`); an arena's a bump padded to `align` by address in its bump chunk when that
    /// chunk is aligned to at least `align` and has room, else a refill (rt.c's
    /// `weir_rt_arena_alloc` and `weir_rt_arena_refill`, one policy: systems.md §7).
    /// Every allocation through an owner comes here, and writes its allocator state (the
    /// data-race monitor's `Loc::Allocator`). An arena's of no bytes is a block of its own at
    /// the root's address for it, `max(align, 16)`, which takes no bump: native code answers
    /// that address with no chunk (rt.c `ZERO_BLOCK`), and no `resize` grows it in place.
    pub(super) fn owner_alloc(
        &mut self,
        r: Id,
        (size, align): (usize, usize),
        then: Got<'p>,
    ) -> R<Mode<'p>> {
        self.access(Loc::Allocator(r), Acc::Write)?;
        if self.regions[r].class == Some(RegionClass::Pool) {
            return self.pool_box(r, (size, align), then);
        }
        if size == 0 {
            let mem = self.root_block(r, (0, align))?;
            return self.got(then, mem);
        }
        let need = bump_size(size);
        let align = align.max(1);
        if let Some(c) = self.bump_chunk(r)
            && align <= self.chunk_align(c)
        {
            let base = self.block_base(c);
            if let Some(at) = self.regions[r].store.fit(base, align, need) {
                self.regions[r].store.take(at, need);
                let mem = Value::Mem {
                    alloc: c,
                    index: at,
                    size,
                };
                return self.got(then, mem);
            }
        }
        self.owner_refill(r, (size, align), then)
    }

    /// A full owner takes its next chunk from its backing at its chunk alignment, raised to
    /// `align` up to `CHUNK_ALIGN_CAP`, sized for the first allocation padded past the header;
    /// a request aligned past the cap takes a dedicated chunk of exactly that, just older than
    /// the bump chunk (rt.c's `weir_rt_arena_refill`).
    fn owner_refill(&mut self, r: Id, (size, align): (usize, usize), then: Got<'p>) -> R<Mode<'p>> {
        let need = bump_size(size);
        let first = pad_to(CHUNK_HDR, align);
        let bump = self.bump_chunk(r);
        if align > CHUNK_ALIGN_CAP {
            let bytes = first.saturating_add(need);
            let then = Leased::Dedicated {
                bytes,
                first,
                size,
                bump,
                then,
            };
            return self.owner_take(r, (bytes, align), then);
        }
        let calign = bump
            .map_or(MIN_BLOCK_ALIGN, |c| self.chunk_align(c))
            .max(align);
        let prev = bump.map_or(0, |c| self.raw[c].len);
        let chunk = chunk_size(prev, first.saturating_add(need));
        let then = Leased::Chunk {
            chunk,
            first,
            need,
            size,
            then,
        };
        self.owner_take(r, (chunk, calign), then)
    }

    /// `resize_raw` through region owner `r` of the block at byte `index` of chunk `c`, `old`
    /// bytes, to `n` bytes: an arena's newest allocation grows or shrinks in place when its
    /// chunk has room; a pool leaves the block as it is, so it fits when it already holds `n`
    /// bytes (native `emit_resize_raw`'s read-back). An arena's block of no bytes never grows in
    /// place (`owner_alloc` made it in no chunk; one shrunk to none stays a bump of 8 but is
    /// refused too, as rt.c refuses it). A `resize` a clause performs on an owner leaves the
    /// block as it is, which the caller reads back (decision 668).
    pub(super) fn owner_resize(
        &mut self,
        r: Id,
        (c, index): (Id, usize),
        old: usize,
        n: usize,
    ) -> R<Value<'p>> {
        self.access(Loc::Allocator(r), Acc::Write)?;
        if self.regions[r].class == Some(RegionClass::Pool) {
            return Ok(Value::Bool(n <= old));
        }
        let fits = old != 0
            && self.bump_chunk(r) == Some(c)
            && (self.regions[r].store).regrows(index, bump_size(old), bump_size(n));
        if fits {
            self.regions[r].store.take(index, bump_size(n));
            return Ok(Value::Bool(true));
        }
        Ok(Value::Bool(false))
    }

    /// `alloc` through pool owner `r` for `then`: a node that no handle names, in a slot of its
    /// own, given back at the pool's release (rt.c's `weir_rt_pool_box`, decision 884): one
    /// backing call per block, the slot table grown first when full.
    fn pool_box(&mut self, r: Id, (size, align): (usize, usize), then: Got<'p>) -> R<Mode<'p>> {
        self.pool_node(r, (size, align), Pooled::Box { size, then })
    }

    /// A pool node's storage of `layout`, from `r`'s backing, for `then` (rt.c's
    /// `weir_rt_pool_alloc`).
    pub(super) fn pool_node(
        &mut self,
        r: Id,
        layout: (usize, usize),
        then: Pooled<'p>,
    ) -> R<Mode<'p>> {
        self.owner_take(r, layout, Leased::Node(then))
    }

    /// Pool `r`'s node `node` came from its backing: the slot table grows first when the node
    /// takes a fresh slot of a full table.
    fn pool_node_leased(&mut self, r: Id, node: Lease, then: Pooled<'p>) -> R<Mode<'p>> {
        let pool = &self.regions[r].pool;
        if pool.fresh_slot() {
            let used = pool.slots();
            let cap = self.regions[r].store.table_slots();
            if used == cap {
                let ncap = if cap == 0 { POOL_FIRST_SLOTS } else { cap * 2 };
                let then = Leased::Table { ncap, node, then };
                return self.owner_take(r, (ncap * POOL_SLOT_BYTES, 8), then);
            }
        }
        self.pooled(r, then, node)
    }

    /// Pool `r`'s node `l` goes to `then`.
    fn pooled(&mut self, r: Id, then: Pooled<'p>, l: Lease) -> R<Mode<'p>> {
        match then {
            Pooled::Box { size, then } => {
                let b = self.new_block(r, size, Over::Lease(l))?;
                self.regions[r].pool.alloc_block(b);
                let mem = Value::Mem {
                    alloc: b,
                    index: 0,
                    size,
                };
                self.got(then, mem)
            }
            Pooled::Gen { v } => self.gen_placed(r, v, l),
        }
    }

    /// An allocation `mem` through a region owner goes to `then`.
    fn got(&mut self, then: Got<'p>, mem: Value<'p>) -> R<Mode<'p>> {
        match then {
            Got::Value => Ok(Mode::Ret(mem)),
            Got::Ref(of) => self.ref_bumped(of),
            Got::RefNode(of) => self.ref_placed(of),
            Got::Realloc { a, len, at, st } => self.realloc_placed(a, len, at, st, &mem),
        }
    }

    /// A pool node's storage goes back to `r`'s backing (`gen_free`).
    pub(super) fn pool_node_free(&mut self, r: Id, l: Lease) -> R<()> {
        self.backing_free(r, l)
    }

    /// Region owner `r`'s storage goes back to its backing at its release: a pool's live nodes
    /// in slot order, then its table; an arena's chunks, newest first.
    pub(super) fn release_owner_storage(&mut self, r: Id) -> R<()> {
        if self.regions[r].store.backing().is_none() {
            return Ok(());
        }
        let nodes: Vec<PoolNode> = self.regions[r].pool.nodes().collect();
        for node in nodes {
            match node {
                PoolNode::Obj(o) => {
                    if let Some(l) = self.objs[o].take_storage() {
                        self.backing_free(r, l)?;
                    }
                }
                PoolNode::Block(b) => self.give_back_block(r, b)?,
            }
        }
        if let Some(t) = self.regions[r].store.take_table() {
            self.backing_free(r, t)?;
        }
        while let Some(c) = self.regions[r].store.pop_chunk() {
            self.give_back_block(r, c)?;
        }
        Ok(())
    }

    /// Owner `r`'s block `b` (a chunk or a pool's block) is freed and its lease goes back
    /// through the backing.
    fn give_back_block(&mut self, r: Id, b: Id) -> R<()> {
        let Some(Over::Lease(l)) = self.raw[b].block.as_ref().map(|k| k.over) else {
            return ill("an owner block over no lease");
        };
        self.free_raw(b, Monitor::RegionLiveness);
        self.backing_free(r, l)
    }

    pub(super) fn inst_region(&self, i: Id) -> R<Id> {
        match self.insts[i].region {
            Some(r) => Ok(r),
            None => ill(format!(
                "`{}` is not an allocator instance serving a region",
                self.insts[i].effect
            )),
        }
    }

    /// An allocation of `what` through `Alloc` instance `i`: its handler is installed (an
    /// `r.alloc` is active where a `with r { … }` lexically encloses it, decision 106), and its
    /// region live.
    pub(super) fn alloc_live(&mut self, i: Id, what: &str) -> R<()> {
        if !self.insts[i].active {
            return viol(
                Monitor::Ambient,
                format!("{what} backed by an inactive `Alloc` handler"),
            );
        }
        if let InstKind::Region(r) = self.insts[i].kind
            && self.regions[r].released()
        {
            return viol(
                Monitor::RegionLiveness,
                format!("{what} backed by a released region"),
            );
        }
        Ok(())
    }
}
