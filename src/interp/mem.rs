//! The memory's records: raw allocations and storage blocks (`RawAlloc`, `StorageBlock`), the
//! leases typed allocations hold on them, a region owner's storage and pool slot table, a
//! frame's chunk, and regions; each with the operations that keep its own invariants. They
//! name no `M`: `storage.rs`, `region.rs` and `raw.rs` run the protocols over them.

use std::collections::BTreeMap;

use super::*;

/// What reaches a raw slot, as a raw violation names it.
#[derive(Clone, Copy)]
pub(super) enum RawUse {
    Op(RawOp),
    /// A use of a borrow made by `ptr_ref`/`ptr_mut`.
    Borrow,
}

impl fmt::Display for RawUse {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RawUse::Op(op) => write!(f, "`{}`", op.name()),
            RawUse::Borrow => f.write_str("a borrow of a raw slot"),
        }
    }
}

/// The allocation a pointer with no provenance names: `ptr_null`'s (R-Provenance clause 2).
pub(super) const NO_ALLOC: Id = Id::MAX;

/// The allocation a `ptr_from_addr` pointer names: memory C owns, which a model hands out as an
/// opaque handle whose slot is its address (research/ffi.md §4.5).
pub(super) const FOREIGN_ALLOC: Id = Id::MAX - 1;

/// Whether a pointer's allocation is storage the interpreter holds.
pub(super) fn backed(alloc: Id) -> bool {
    alloc < FOREIGN_ALLOC
}

/// A `Mem` operand: its storage block, slot and size.
pub(super) fn mem_block(v: Option<Value<'_>>, op: &str) -> R<(usize, usize, usize)> {
    match v {
        Some(Value::Mem { alloc, index, size }) => Ok((alloc, index, size)),
        _ => ill(format!("`{op}` takes a storage block")),
    }
}

/// A raw allocation (`alloc_raw`), or a storage block (`storage.rs`): `len` slots, uninitialised
/// until written; `freed` once `free_raw` has run or its region was released, when its slots are
/// freed too, or once `realloc_raw` moved its slots to another allocation (`moved`). An array's
/// view (`elems`) is none of these: its slots are the array's elements.
#[derive(Clone)]
pub(super) struct RawAlloc<'p> {
    pub(super) region: Id,
    pub(super) len: usize,
    /// The initialised slots, by index: what the allocation costs the interpreter is the slots
    /// written, each by a step, not its length, so making, resizing or releasing a megabyte
    /// does no work per slot (the fuel and memory it is charged go by `len`).
    pub(super) slots: BTreeMap<usize, Value<'p>>,
    /// Whether a slot has held an object: where none has, a footprint over the slots holds
    /// nothing in place (`Na::missing`).
    pub(super) objects: bool,
    pub(super) freed: bool,
    pub(super) moved: bool,
    /// Static byte strings may be read through a pointer, never written.
    pub(super) read_only: bool,
    /// What it counts against `MAX_MEMORY`.
    pub(super) charged: usize,
    /// The bytes of one slot: the element's canonical size (1 for a block's `u8`s).
    pub(super) elem: usize,
    /// A typed allocation's bytes, where its `alloc` placed it; none in an owner's own bump.
    pub(super) storage: Option<Lease>,
    /// A storage block's bookkeeping; none for a typed allocation.
    pub(super) block: Option<StorageBlock>,
    /// The alignment of its slots (`align(T)` for `alloc_raw<T>`, 1 for a block's bytes):
    /// the low address bits a pointer into it may carry as mark bits (`ptr_tag`).
    pub(super) align: usize,
    /// The inline array whose view this is (`array_view`): its slots are that object's fields,
    /// its `len` the array's, `elem` and `align` its element's; `slots` stays empty, and it is
    /// in no region's `raws`, nor freed or resized, as the array's storage is its own.
    pub(super) elems: Option<Id>,
    /// The write stamps of its slots (frozen-referent, `M::stamp_write`).
    pub(super) stamps: Stamps,
    /// The latest write stamp of any of its slots or of what one holds in place, which a use of
    /// a view of it checks first (`M::view_stamp`).
    pub(super) top: u64,
}

impl<'p> RawAlloc<'p> {
    /// Slot `k`'s value, if initialised.
    pub(super) fn slot(&self, k: usize) -> Option<&Value<'p>> {
        self.slots.get(&k)
    }
    /// Sets slot `k` to `v` (uninitialised for `None`), returning what it held.
    pub(super) fn set(&mut self, k: usize, v: Option<Value<'p>>) -> Option<Value<'p>> {
        match v {
            Some(v) => {
                self.objects |= v.object().is_some();
                self.slots.insert(k, v)
            }
            None => self.slots.remove(&k),
        }
    }
    /// The initialised slots of `lo .. hi` were written at `t`, the newest stamp: at once where
    /// the allocation's initialised slots have no gap, as a `Buf`'s, else slot by slot.
    pub(super) fn stamp_run(&mut self, lo: usize, hi: usize, t: u64) {
        let ends = self
            .slots
            .first_key_value()
            .zip(self.slots.last_key_value());
        let Some(((&first, _), (&last, _))) = ends else {
            return;
        };
        if last - first == self.slots.len() - 1 {
            self.stamps.set_run(lo.max(first), hi.min(last + 1), t);
        } else {
            for (&k, _) in self.slots.range(lo..hi) {
                self.stamps.set(k, t);
            }
        }
    }
    /// The dead allocation, as a raw violation names it.
    pub(super) fn gone(&self) -> &'static str {
        if self.moved {
            "a raw allocation `realloc_raw` moved"
        } else {
            "a freed raw allocation"
        }
    }

    /// A raw allocation (`alloc_raw`) of `len` slots in `region`, uninitialised, counting
    /// `charged` against `MAX_MEMORY`.
    pub(super) fn typed(region: Id, len: usize, charged: usize) -> Self {
        RawAlloc {
            region,
            len,
            slots: BTreeMap::new(),
            objects: false,
            freed: false,
            moved: false,
            read_only: false,
            charged,
            elem: 1,
            storage: None,
            block: None,
            align: 1,
            elems: None,
            stamps: Stamps::default(),
            top: 0,
        }
    }

    /// A storage block of `len` bytes in `region`, over `over`, with no lease yet.
    pub(super) fn block(region: Id, len: usize, over: Over) -> Self {
        RawAlloc {
            region,
            len,
            slots: Default::default(),
            objects: false,
            freed: false,
            moved: false,
            read_only: false,
            charged: 0,
            elem: 1,
            storage: None,
            block: Some(StorageBlock {
                over,
                leases: Vec::new(),
            }),
            align: 1,
            elems: None,
            stamps: Default::default(),
            top: 0,
        }
    }

    /// The view of inline array `o` (`array_view`): `len` elements of `elem` bytes aligned to
    /// `align`, in `region`.
    pub(super) fn view(region: Id, len: usize, elem: usize, align: usize, o: Id) -> Self {
        RawAlloc {
            region,
            len,
            slots: Default::default(),
            objects: false,
            freed: false,
            moved: false,
            read_only: false,
            charged: 0,
            elem,
            storage: None,
            block: None,
            align,
            elems: Some(o),
            stamps: Default::default(),
            top: 0,
        }
    }
}

/// The write stamps of a raw allocation's slots, 0 for one never written. A write of many slots
/// at one stamp (`RawAlloc::stamp_run`) is one run, whatever its length: a device read of a few
/// bytes into a large buffer costs those bytes.
#[derive(Clone, Default)]
pub(super) struct Stamps {
    /// The latest stamp of each slot written alone.
    each: BTreeMap<usize, u64>,
    /// Disjoint runs by first slot: each one's end and stamp.
    runs: BTreeMap<usize, (usize, u64)>,
}

impl Stamps {
    /// Slot `k` was written at `t`, the newest stamp.
    pub(super) fn set(&mut self, k: usize, t: u64) {
        self.each.insert(k, t);
    }

    /// Slots `lo .. hi` were written at `t`, the newest stamp: older runs keep what they cover
    /// outside it.
    fn set_run(&mut self, lo: usize, hi: usize, t: u64) {
        if hi <= lo {
            return;
        }
        while let Some((&a, &(b, old))) = self.runs.range(..hi).next_back()
            && lo < b
        {
            self.runs.remove(&a);
            if hi < b {
                self.runs.insert(hi, (b, old));
            }
            if a < lo {
                self.runs.insert(a, (lo, old));
            }
        }
        self.runs.insert(lo, (hi, t));
    }

    /// Slot `k`'s stamp: its own write's or its run's, whichever is newer.
    pub(super) fn get(&self, k: usize) -> u64 {
        let own = self.each.get(&k).copied().unwrap_or(0);
        match self.runs.range(..=k).next_back() {
            Some((_, &(hi, t))) if k < hi => own.max(t),
            _ => own,
        }
    }
}

impl crate::por::Owns for RawAlloc<'_> {
    /// Its slots, a B-tree, whose copy allocated about 125 bytes a slot of 56 (`(usize,
    /// Value)`, since `Access` carries two instances, decision 7841) whatever order the slots
    /// were written in, ascending, descending or interleaved (tests/copies.rs).
    fn owned(&self) -> usize {
        self.slots.len() * 20 / 9 * std::mem::size_of::<(usize, Value<'_>)>()
    }
}

/// A frame's chunk (R-FrameAlloc): the `Alloc` instance it came from and the block, given
/// back through that instance's `free` when the frame ends. The block is its `Value::Mem`'s
/// fields, so a frame holding a chunk (`K::Call`, `K::Clause`, `K::WithBody`) is no larger than
/// the largest other frame kind: every frame is moved on each push, pop and capture.
#[derive(Clone)]
pub(super) struct FrameChunk {
    pub(super) inst: Id,
    alloc: Id,
    index: usize,
    size: usize,
}

impl FrameChunk {
    /// Instance `inst`'s chunk: `size` bytes at slot `index` of block `alloc`.
    pub(super) fn new(inst: Id, alloc: Id, index: usize, size: usize) -> Self {
        FrameChunk {
            inst,
            alloc,
            index,
            size,
        }
    }

    /// The chunk's block.
    pub(super) fn mem<'p>(&self) -> Value<'p> {
        Value::Mem {
            alloc: self.alloc,
            index: self.index,
            size: self.size,
        }
    }
}

/// Where a typed allocation's bytes are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Lease {
    pub(super) block: Id,
    pub(super) off: usize,
    pub(super) size: usize,
    pub(super) align: usize,
}

/// What a block's bytes are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Over {
    /// The root's (or the compile-time root's) own, at modelled address `.0`: its `free`
    /// releases it. An arena's block of no bytes is one too, at the root's address for it, in
    /// the arena's region, whose release ends it (`owner_alloc`, decision 15263).
    Root(usize),
    /// The bytes `.1..` of byte array `.0` (`bytes_storage`), byte `.1` at modelled address
    /// `.2`.
    Bytes(Id, usize, usize),
    /// A region owner's chunk, pool node table or node: lease `.0` of another block.
    Lease(Lease),
}

/// A storage block's bookkeeping.
#[derive(Clone)]
pub(super) struct StorageBlock {
    pub(super) over: Over,
    /// The live leases on it: `(offset, size)`.
    pub(super) leases: Vec<(usize, usize)>,
}

/// `at` padded up to a multiple of `align` (saturating): an arena's one padding rule, rt.c's
/// `arena_pad`.
pub(super) fn pad_to(at: usize, align: usize) -> usize {
    at.checked_next_multiple_of(align.max(1))
        .unwrap_or(usize::MAX)
}

/// A region owner's storage, all of it from its backing `Alloc`: its chunks and the bump in the
/// newest, and a pool's slot table. `storage.rs` runs the allocation protocol over it.
#[derive(Clone, Default)]
pub(super) struct OwnerStore {
    /// The backing `Alloc` instance (`arena[c]()`'s `c`).
    backing: Option<Id>,
    /// Chunks, oldest first: each a block over a lease of the backing's storage.
    chunks: Vec<Id>,
    /// The bump offset and end in the newest chunk.
    cur: usize,
    end: usize,
    /// A pool's slot table: its lease and slot capacity.
    table: Option<(Lease, usize)>,
}

impl OwnerStore {
    /// The store of an owner whose backing is `backing`, holding nothing yet.
    pub(super) fn backed_by(backing: Id) -> Self {
        OwnerStore {
            backing: Some(backing),
            ..OwnerStore::default()
        }
    }

    /// The backing `Alloc` instance; none for a region no owner made.
    pub(super) fn backing(&self) -> Option<Id> {
        self.backing
    }

    /// The newest chunk, which it bumps in unless that one is dedicated.
    pub(super) fn newest(&self) -> Option<Id> {
        self.chunks.last().copied()
    }

    /// Where in the bump chunk, whose first byte is at address `base`, `need` bytes padded to
    /// `align` by address fit, if they do.
    pub(super) fn fit(&self, base: usize, align: usize, need: usize) -> Option<usize> {
        let at = pad_to(base + self.cur, align) - base;
        (at <= self.end && need <= self.end - at).then_some(at)
    }

    /// Whether the bump chunk's newest allocation, at `index` taking `old` bytes, can take
    /// `new` bytes instead in place.
    pub(super) fn regrows(&self, index: usize, old: usize, new: usize) -> bool {
        index + old == self.cur && new <= self.end - index
    }

    /// The bump chunk gives `need` bytes at `at` (where they `fit`, or its newest allocation's
    /// own place as it `regrows`): it bumps on past them.
    pub(super) fn take(&mut self, at: usize, need: usize) {
        self.cur = at + need;
    }

    /// Chunk `c` of `len` bytes is the bump chunk now, its first `used` bytes taken.
    pub(super) fn add_chunk(&mut self, c: Id, used: usize, len: usize) {
        self.chunks.push(c);
        self.cur = used;
        self.end = len;
    }

    /// Chunk `c`, dedicated to one allocation aligned past the cap, goes just older than the
    /// bump chunk when there is one (`bumping`), so the bump goes on where it was.
    pub(super) fn add_dedicated(&mut self, c: Id, bumping: bool) {
        let at = self.chunks.len() - usize::from(bumping);
        self.chunks.insert(at, c);
    }

    /// The pool slot table's capacity, in slots: 0 before its first.
    pub(super) fn table_slots(&self) -> usize {
        self.table.map_or(0, |(_, c)| c)
    }

    /// The pool's slot table moves to lease `t` of `slots` slots; the lease it had, for the
    /// backing to take back.
    pub(super) fn grow_table(&mut self, t: Lease, slots: usize) -> Option<Lease> {
        self.table.replace((t, slots)).map(|(old, _)| old)
    }

    /// The slot table's lease, taken at the owner's release.
    pub(super) fn take_table(&mut self) -> Option<Lease> {
        self.table.take().map(|(t, _)| t)
    }

    /// The newest chunk, taken at the owner's release: newest first.
    pub(super) fn pop_chunk(&mut self) -> Option<Id> {
        self.chunks.pop()
    }
}

impl crate::por::Owns for OwnerStore {
    /// Its chunks, listed.
    fn owned(&self) -> usize {
        crate::por::heap(&self.chunks)
    }
}

/// What a pool slot holds: a `gen_new` node's object, or a block through the pool's `alloc`
/// (a box, a raw block, another owner's storage), which no handle names (rt.c's
/// `weir_rt_pool_box`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum PoolNode {
    Obj(Id),
    Block(Id),
}

#[derive(Clone, Debug)]
struct PoolSlot {
    generation: u32,
    node: Option<PoolNode>,
    quarantined: bool,
}

#[derive(Default, Clone, Debug)]
pub(super) struct PoolTable {
    slots: Vec<PoolSlot>,
    free_list: Vec<u32>,
}

impl PoolTable {
    /// The next node takes a fresh slot, not a freed one.
    pub(super) fn fresh_slot(&self) -> bool {
        self.free_list.is_empty()
    }

    /// How many slots the table holds, free or not.
    pub(super) fn slots(&self) -> usize {
        self.slots.len()
    }

    /// The nodes the slots hold, in slot order.
    pub(super) fn nodes(&self) -> impl Iterator<Item = PoolNode> + '_ {
        self.slots.iter().filter_map(|s| s.node)
    }

    /// `node` takes the most recently freed slot, else a fresh one: its slot and generation.
    fn take(&mut self, node: PoolNode) -> (u32, u32) {
        if let Some(slot) = self.free_list.pop() {
            let s = &mut self.slots[slot as usize];
            s.node = Some(node);
            return (slot, s.generation);
        }
        let slot = self.slots.len() as u32;
        self.slots.push(PoolSlot {
            generation: 1,
            node: Some(node),
            quarantined: false,
        });
        (slot, 1)
    }

    pub(super) fn alloc(&mut self, obj: Id) -> (u32, u32) {
        self.take(PoolNode::Obj(obj))
    }

    /// Block `b` takes a slot no handle names: it stays until the pool's release.
    pub(super) fn alloc_block(&mut self, b: Id) {
        self.take(PoolNode::Block(b));
    }

    pub(super) fn free(&mut self, slot: u32, generation: u32) -> Option<Id> {
        let s = self.slots.get_mut(slot as usize)?;
        if s.quarantined || s.generation != generation {
            return None;
        }
        let Some(PoolNode::Obj(obj)) = s.node else {
            return None;
        };
        s.node = None;
        if s.generation == u32::MAX {
            s.quarantined = true;
        } else {
            s.generation += 1;
            self.free_list.push(slot);
        }
        Some(obj)
    }

    pub(super) fn get(&self, slot: u32, generation: u32) -> Option<Id> {
        let s = self.slots.get(slot as usize)?;
        match s.node {
            Some(PoolNode::Obj(o)) if !s.quarantined && s.generation == generation => Some(o),
            _ => None,
        }
    }
}

/// Where a region is in its life.
#[derive(Clone, Copy, PartialEq, Eq)]
enum RegionState {
    Live,
    /// A tracked or pool release is running its glue: an `Rc` destroyed by that glue only
    /// decrements.
    Releasing,
    Released,
}

#[derive(Clone)]
pub(super) struct Region {
    pub(super) class: Option<RegionClass>,
    state: RegionState,
    pub(super) objs: Vec<Id>,
    /// Registered destructors, in registration order; `None` where `gen_free` took one back.
    tracked: Vec<Option<Id>>,
    /// Where each live pool object sits in `tracked`, so `gen_free` takes it back in O(1).
    tracked_at: IdMap<Id, usize>,
    /// The raw allocations made in it.
    pub(super) raws: Vec<Id>,
    /// Slot table for a `Pool` region.
    pub(super) pool: PoolTable,
    /// An owner's storage, from its backing `Alloc`.
    pub(super) store: OwnerStore,
    /// In a walked run, the block activation that made the owner: its code has the backing
    /// in view (`M::backing_ran`).
    pub(super) made_in: Option<Id>,
}

impl crate::por::Owns for Region {
    /// Its objects, destructors and raw allocations, listed, and an owner's chunks.
    fn owned(&self) -> usize {
        use crate::por::heap;
        heap(&self.objs) + heap(&self.tracked) + heap(&self.raws) + self.store.owned()
    }
}

impl Region {
    pub(super) fn released(&self) -> bool {
        self.state == RegionState::Released
    }

    pub(super) fn releasing(&self) -> bool {
        self.state == RegionState::Releasing
    }

    /// A tracked or pool release starts running its glue; a released region stays released.
    pub(super) fn start_release(&mut self) {
        if self.state == RegionState::Live {
            self.state = RegionState::Releasing;
        }
    }

    /// A live region of `class`, holding nothing yet.
    pub(super) fn new(class: Option<RegionClass>) -> Self {
        Region {
            class,
            state: RegionState::Live,
            objs: Vec::new(),
            tracked: Vec::new(),
            tracked_at: IdMap::default(),
            raws: Vec::new(),
            pool: PoolTable::default(),
            store: OwnerStore::default(),
            made_in: None,
        }
    }

    /// Its release has run: what it held is gone.
    pub(super) fn mark_released(&mut self) {
        self.state = RegionState::Released;
    }

    /// An owner's region takes its storage from `backing`, the owner's `Alloc` instance.
    pub(super) fn back_with(&mut self, backing: Id) {
        self.store = OwnerStore::backed_by(backing);
    }

    /// Whether an owner made it (`arena`, `tracked_arena`, `pool`), not a frame or the heap.
    pub(super) fn owned(&self) -> bool {
        self.class.is_some()
    }

    /// Object `o` is placed in it; a `track`ed one registers its destructor, which a tracked or
    /// pool release runs.
    pub(super) fn place(&mut self, o: Id, track: bool) {
        self.objs.push(o);
        if track {
            self.track(o);
        }
    }

    /// A raw allocation or storage block, `a`, is made in it.
    pub(super) fn add_raw(&mut self, a: Id) {
        self.raws.push(a);
    }

    /// Object `o` registers its destructor, in registration order.
    fn track(&mut self, o: Id) {
        if self.class == Some(RegionClass::Pool) {
            self.tracked_at.insert(o, self.tracked.len());
        }
        self.tracked.push(Some(o));
    }

    /// The destructors registered and not taken back, newest first: what its release runs.
    pub(super) fn tracked(&self) -> impl Iterator<Item = Id> + '_ {
        self.tracked.iter().rev().flatten().copied()
    }

    /// Pool object `o`'s destructor is taken back (`gen_free`), if it registered one.
    pub(super) fn untrack(&mut self, o: Id) {
        if let Some(j) = self.tracked_at.remove(&o) {
            self.tracked[j] = None;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{OwnerStore, PoolTable, RawAlloc, Stamps};
    use crate::interp::Value;

    /// Runs of one stamp give every slot what stamping each slot gives, whatever the order and
    /// overlap of the runs, the writes between them and the slots emptied after, over buffers
    /// with a gap in what is initialised and without one.
    #[test]
    fn a_run_stamps_each_slot_as_a_write_of_it_does() {
        const N: usize = 12;
        let mut seed = 1u64;
        let mut below = |n: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % n as u64) as usize
        };
        let mut runs = 0;
        for _ in 0..2000 {
            let mut raw = RawAlloc::typed(0, N, N);
            let mut model = [0u64; N];
            let first = below(3);
            for k in first..first + below(N - 2) {
                raw.set(k, Some(Value::Unit));
            }
            for t in 1..20 {
                let k = below(N);
                match below(4) {
                    0 => {
                        raw.set(k, None);
                    }
                    1 => {
                        raw.set(k, Some(Value::Unit));
                        raw.stamps.set(k, t);
                        model[k] = t;
                    }
                    _ => {
                        let hi = k + below(N - k + 1);
                        raw.stamp_run(k, hi, t);
                        for (j, m) in model.iter_mut().enumerate().take(hi).skip(k) {
                            if raw.slot(j).is_some() {
                                *m = t;
                            }
                        }
                    }
                }
                runs = runs.max(raw.stamps.runs.len());
                let got: Vec<u64> = (0..N).map(|k| raw.stamps.get(k)).collect();
                assert_eq!(got, model);
            }
        }
        assert!(runs > 2, "no run was cut by a later one");
    }

    /// A run of slots over a dense buffer is one record, whatever its length.
    #[test]
    fn a_run_over_a_dense_buffer_is_one_record() {
        let mut raw = RawAlloc::typed(0, 1000, 1000);
        for k in 0..900 {
            raw.set(k, Some(Value::Unit));
        }
        raw.stamp_run(10, 1000, 1);
        raw.stamp_run(20, 1000, 2);
        let Stamps { each, runs } = &raw.stamps;
        assert!(each.is_empty());
        let runs: Vec<_> = runs.iter().map(|(&lo, &(hi, t))| (lo, hi, t)).collect();
        assert_eq!(runs, [(10, 20, 1), (20, 900, 2)]);
    }

    /// A chunk dedicated to one allocation aligned past the cap is the newest while the owner
    /// has no other, else goes just older than the bump chunk, which keeps serving; the release
    /// gives every chunk back, newest first (rt.c's `weir_rt_arena_refill`). The corpus's
    /// `A-mut-interp-arena-chunk-reuse` reads only the chunks taken, never those given back.
    #[test]
    fn a_dedicated_chunk_goes_just_older_than_the_bump_chunk() {
        let mut s = OwnerStore::backed_by(0);
        s.add_dedicated(5, false);
        assert_eq!(s.newest(), Some(5));
        s.add_chunk(6, 16, 4096);
        s.add_dedicated(7, true);
        assert_eq!(s.newest(), Some(6));
        let given_back = [s.pop_chunk(), s.pop_chunk(), s.pop_chunk(), s.pop_chunk()];
        assert_eq!(given_back, [Some(6), Some(7), Some(5), None]);
    }

    #[test]
    fn pool_slot_quarantines_at_u32_max_instead_of_wrapping() {
        let mut pool = PoolTable::default();
        let (slot, g0) = pool.alloc(10);
        assert_eq!((slot, g0), (0, 1));
        assert_eq!(pool.free(slot, g0), Some(10));
        let (slot2, g1) = pool.alloc(11);
        assert_eq!((slot2, g1), (0, 2));
        assert_eq!(pool.get(slot, g0), None);
        assert_eq!(pool.get(slot, g1), Some(11));

        // Fast-forward generation to u32::MAX - 1 and verify one more free bumps to MAX,
        // then freeing at MAX quarantines the slot so a subsequent alloc uses a fresh slot.
        pool.slots[0].generation = u32::MAX - 1;
        assert_eq!(pool.free(0, u32::MAX - 1), Some(11));
        assert!(!pool.slots[0].quarantined);
        let (s_max, g_max) = pool.alloc(12);
        assert_eq!((s_max, g_max), (0, u32::MAX));
        assert_eq!(pool.free(0, u32::MAX), Some(12));
        assert!(pool.slots[0].quarantined);
        assert!(pool.free_list.is_empty());
        assert_eq!(pool.get(0, u32::MAX), None);
        assert_eq!(pool.get(0, 1), None);
        let (s_next, g_next) = pool.alloc(13);
        assert_eq!((s_next, g_next), (1, 1));
    }
}
