//! Partial-order reduction for `explore` (decision 403).
//!
//! A transition is one simulated thread's run from one scheduling point to the next. Its
//! footprint lists the run state it reads and writes, through `Tracked` containers and the race
//! shadow, so two transitions commute when their footprints do not conflict. Sleep sets then skip
//! schedules that only reorder commuting transitions. Only a point's continue option is put to
//! sleep: a switch costs a preemption, and a switch-vs-switch entry is not cost-sound under a
//! preemption bound (decision 403).

use std::cell::Cell;
use std::collections::{HashMap, VecDeque};
use std::hash::BuildHasherDefault;
use std::ops::{Index, IndexMut};
use std::sync::Arc as Rc;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

/// FxHash for the run's integer-keyed maps: SipHash was ~9% of `weir explore kvd.w`.
#[derive(Default)]
pub(crate) struct IdHasher(u64);

pub(crate) type IdMap<K, V> = HashMap<K, V, BuildHasherDefault<IdHasher>>;

impl std::hash::Hasher for IdHasher {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|&b| self.write_u64(u64::from(b)));
    }
    fn write_u64(&mut self, x: u64) {
        self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(0x51_7c_c1_b7_27_22_0a_95);
    }
    fn write_u32(&mut self, x: u32) {
        self.write_u64(u64::from(x));
    }
    fn write_usize(&mut self, x: usize) {
        self.write_u64(x as u64);
    }
    fn write_isize(&mut self, x: isize) {
        self.write_u64(x as u64);
    }
}

/// Which reductions `explore` applies. `None` visits every path the bounds allow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reduction {
    None,
    SleepSets,
}

/// The state container a resource belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Field {
    Cells,
    Objs,
    Insts,
    Regions,
    Conts,
    Queues,
    Atomics,
    Mutexes,
    Tables,
    Sims,
    Groups,
    /// What owns each `held` literal's moved cells (`interp::Moves`).
    Helds,
    Fds,
    /// The simulated device's file tree, one resource per node.
    Files,
    Clocks,
    /// Per strand, what its fences order (`Hb::fence`); only the strand's own code touches its
    /// entry.
    Fences,
    /// Raw allocations (`alloc_raw`): their slots are state `unsafe` code reads and writes.
    Raws,
    /// Handler instances' clause-entry counts, beside `Insts` so an entry commutes with reads of
    /// the instance.
    Entries,
    /// Slot table `.0`'s waker slots.
    Wakers(usize),
    /// Slot table `.0`'s ready queue (`Queue`).
    Ready(usize),
    /// Slot table `.0`'s continuations handed to each simulated thread and not yet taken.
    Hands(usize),
    /// Slot table `.0`'s per-thread counts of continuations taken and not yet done.
    Running(usize),
    /// A slot table's row of hand-outs (`interp::slots::Row`), one resource per table: every
    /// `slot_next` writes it.
    Row,
    /// Slot table `.0`'s per-thread labels of what each puts into the table (`slot_label`).
    Labels(usize),
    /// Slot table `.0`'s per-thread clocks of the ends of the tasks each simulated thread ran.
    Done(usize),
    /// A slot table's in-flight ops, one resource per table.
    Inflight,
    /// A slot table's storage through a user backing (`interp::slots::SlotStore`): how many
    /// slots are in use, which decides where the slot array grows, one resource per table.
    SlotStore,
    /// A slot table's task groups (`interp::slots::GroupSlot`), one resource per table: a
    /// task's end, a join, a close and a cancel each read and write its group's count.
    TaskGroups,
    /// The simulated device's virtual clock (`op_now`), one resource: completed timers move it to
    /// their deadlines, which commute (`commuting_mut`), and a clock read conflicts with each.
    DeviceClock,
    /// How many simulated threads sleep out a deadline (`SimState::Sleep`), one resource: a
    /// sleep's start and end write it, and a reap that orders timers against sleepers reads it.
    Sleepers,
    /// The simulated device's completion order on this path (`M::oldest_first`), one resource:
    /// fixed by the first reap that chooses it, read by every reap that orders by it.
    DeviceOrder,
    /// The simulated device's entropy stream position (`op_getrandom`), one resource: each draw
    /// reads and advances it, so two draws conflict.
    DeviceEntropy,
    /// The simulated tree's inode counter (`files::meta`), one resource: each node made reads
    /// and advances it, so two creations conflict.
    Inodes,
}

impl Field {
    /// Whether ids are opaque, so two appends commute: no value shows one and no code orders by
    /// one. `Fds` show (`fd 3`), `Sims` order the candidates,
    /// `Hands` and `Running` are indexed by thread.
    fn allocates(self) -> bool {
        match self {
            Field::Cells
            | Field::Objs
            | Field::Insts
            | Field::Regions
            | Field::Conts
            | Field::Queues
            | Field::Atomics
            | Field::Mutexes
            | Field::Tables
            | Field::Groups
            | Field::Raws
            | Field::Entries
            | Field::Files
            | Field::Helds
            | Field::Wakers(_) => true,
            Field::Sims
            | Field::Fds
            | Field::Clocks
            | Field::Fences
            | Field::Ready(_)
            | Field::Hands(_)
            | Field::Running(_)
            | Field::Row
            | Field::Labels(_)
            | Field::Done(_)
            | Field::Inflight
            | Field::SlotStore
            | Field::TaskGroups
            | Field::DeviceClock
            | Field::DeviceEntropy
            | Field::Sleepers
            | Field::DeviceOrder
            | Field::Inodes => false,
        }
    }
}

/// One resource: a slot of a container, a container's length, a queue's head, the race shadow
/// of a location, or whether accesses are recorded (set by the first fork).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Key {
    At(Field, usize),
    Len(Field),
    Head(Field),
    Shadow(Loc),
    Recording,
}

/// A plain location the data-race monitor shadows; each `.0` is the interpreter's id of the
/// object, instance, queue, region or raw allocation it lies in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Loc {
    Cell(usize),
    Field(usize, usize),
    Inst(usize, usize),
    Queue(usize),
    /// Slot `.1` of pool region `.0`: its value and generation.
    PoolSlot(usize, u32),
    /// The allocator state of region `.0` (an arena's bump pointer, a pool's free list).
    Allocator(usize),
    /// Slot `.1` of raw allocation `.0`, reached through a raw pointer or a borrow of it.
    Raw(usize, usize),
}

/// How a transition accesses one resource. Two appends commute: they renumber fresh ids or add
/// to a counter, and read neither (decision 403).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Touch {
    Read,
    Append,
    Write,
}

impl Touch {
    fn conflicts(self, other: Touch) -> bool {
        !matches!(
            (self, other),
            (Touch::Read, Touch::Read) | (Touch::Append, Touch::Append)
        )
    }
}

/// What a transition accesses, and whether it spent a device budget.
#[derive(Clone, Default)]
pub(crate) struct Footprint {
    keys: IdMap<Key, Touch>,
    costly: bool,
    /// The last access joined and what it joined to: most accesses repeat it.
    last: Option<(Key, Touch)>,
}

impl Footprint {
    /// Joins a second access to one resource: two different accesses make a write.
    fn touch(&mut self, k: Key, a: Touch) {
        if let Some((lk, la)) = self.last
            && lk == k
            && (la == a || la == Touch::Write)
        {
            return;
        }
        let joined = self
            .keys
            .entry(k)
            .and_modify(|old| {
                if *old != a {
                    *old = Touch::Write;
                }
            })
            .or_insert(a);
        self.last = Some((k, *joined));
    }

    fn clear(&mut self) {
        self.keys.clear();
        self.costly = false;
        self.last = None;
    }

    /// Whether the two transitions may not commute: they share a resource with a conflicting access.
    pub fn conflicts(&self, other: &Footprint) -> bool {
        let (small, big) = if self.keys.len() <= other.keys.len() {
            (self, other)
        } else {
            (other, self)
        };
        small
            .keys
            .iter()
            .any(|(k, &a)| big.keys.get(k).is_some_and(|&b| a.conflicts(b)))
    }

    /// Adds `other`'s accesses and cost to this footprint.
    pub fn merge(&mut self, other: &Footprint) {
        for (&k, &a) in &other.keys {
            self.touch(k, a);
        }
        self.costly |= other.costly;
    }

    pub fn costly(&self) -> bool {
        self.costly
    }

    /// Marks the transition as having spent a device budget.
    fn mark_costly(&mut self) {
        self.costly = true;
    }
}

/// The footprint of the running transition; records nothing unless sleep sets are on. Shared
/// by every `Tracked` of a run and, through a checkpoint, by runs on other explore workers
/// (explore.rs `Shelf`): those have it off, so they share only `epoch`, which matters only on.
pub(crate) struct Log {
    on: bool,
    /// Inside `unrecorded`: the scheduler is probing state, not the program accessing it.
    probing: AtomicBool,
    /// Counts transitions, so a `Tracked` can tell its own appends from older ones.
    epoch: AtomicU64,
    seg: Mutex<Footprint>,
}

impl Log {
    /// A log that records footprints only when `on`: a run under sleep sets.
    pub fn new(on: bool) -> Rc<Log> {
        Rc::new(Log {
            on,
            probing: AtomicBool::new(false),
            epoch: AtomicU64::new(0),
            seg: Mutex::default(),
        })
    }

    fn seg(&self) -> std::sync::MutexGuard<'_, Footprint> {
        self.seg.lock().unwrap_or_else(|p| p.into_inner())
    }

    fn epoch(&self) -> u64 {
        self.epoch.load(Ordering::Relaxed)
    }

    pub fn touch(&self, k: Key, a: Touch) {
        if self.on && !self.probing.load(Ordering::Relaxed) {
            self.seg().touch(k, a);
        }
    }

    /// Runs `f` without recording: which threads are runnable is the scheduler's question, and
    /// two commuting transitions leave the same state, so the same threads runnable, either way.
    pub fn unrecorded<R>(&self, f: impl FnOnce() -> R) -> R {
        let was = self.probing.swap(true, Ordering::Relaxed);
        let r = f();
        self.probing.store(was, Ordering::Relaxed);
        r
    }

    /// Ends the running transition: `f` sees its footprint, then an empty one starts. Off, the
    /// footprint is always empty.
    pub fn end(&self, f: impl FnOnce(&Footprint)) {
        self.epoch.fetch_add(1, Ordering::Relaxed);
        if !self.on {
            return f(&Footprint::default());
        }
        let mut seg = self.seg();
        f(&seg);
        seg.clear();
    }

    /// Marks the running transition as having spent a device budget.
    pub fn mark_costly(&self) {
        if self.on {
            self.seg().mark_costly();
        }
    }
}

/// The bytes of elements a chunk of `Chunks` holds at most: what a write to a chunk a copy
/// shares copies (docs/research/explore-checkpoints.md §10).
const CHUNK_BYTES: usize = 1024;

/// The bytes, with what they own, up to which a share leaves a flat `Chunks` flat for the copy
/// to copy whole: a small container costs a copy less than a chunk table, and its reads stay
/// flat on a resumed path. 8 KiB, measured against 0, 4 and 16 KiB over every tests/std
/// program, echo and Raft (docs/research/explore-checkpoints.md §11).
const WHOLE_BYTES: usize = 8192;

/// A vector stored in chunks, each its own or shared with copies of it (`share`): a copy costs
/// a count per chunk, a write to a chunk a copy shares copies that chunk alone, and a read
/// costs one load more than a flat vector's. A chunk it owns is written in place, with no
/// atomic operation: only an explore checkpoint shares them (`interp::M::share`). Until a
/// share finds it holding more than `WHOLE_BYTES` its elements are one flat vector, as a run
/// that takes no checkpoint keeps them, which a copy copies whole, and the container is a
/// vector and one word wide.
#[derive(Clone)]
pub(crate) struct Chunks<T> {
    /// Every element while no share has chunked them; empty after.
    flat: Vec<T>,
    table: Option<Box<Table<T>>>,
}

/// The chunks of `Chunks` once shared.
#[derive(Clone)]
struct Table<T> {
    parts: Vec<Part<T>>,
    len: usize,
    /// The elements of the chunks made or copied since the last `share`.
    own: usize,
}

/// A chunk of `Chunks`: its elements in `own`, or behind `shared` once shared.
#[derive(Clone)]
struct Part<T> {
    own: Vec<T>,
    shared: Option<Rc<Vec<T>>>,
}

impl<T> Part<T> {
    #[inline(always)]
    fn items(&self) -> &[T] {
        match &self.shared {
            Some(s) => s,
            None => &self.own,
        }
    }
}

impl<T> Table<T> {
    /// `log2` of the elements a chunk holds: as many as fit in `CHUNK_BYTES`, at least one.
    const BITS: u32 = ((CHUNK_BYTES / std::mem::size_of::<T>()) | 1).ilog2();
    const CAP: usize = 1 << Self::BITS;
    const MASK: usize = Self::CAP - 1;

    #[inline]
    fn get(&self, i: usize) -> &T {
        &self.parts[i >> Self::BITS].items()[i & Self::MASK]
    }
}

impl<T: Clone> Table<T> {
    /// `get`, for a write: a shared chunk is made its own first.
    #[inline]
    fn get_mut(&mut self, i: usize) -> &mut T {
        let c = i >> Self::BITS;
        if self.parts[c].shared.is_some() {
            self.unshare(c);
        }
        &mut self.parts[c].own[i & Self::MASK]
    }

    /// Chunk `c` becomes its own: a copy of the shared one, or that one once no copy holds it.
    #[cold]
    #[inline(never)]
    fn unshare(&mut self, c: usize) {
        let p = &mut self.parts[c];
        if let Some(s) = p.shared.take() {
            p.own = Rc::unwrap_or_clone(s);
            self.own += p.own.len();
        }
    }

    /// Appends `x` to its last chunk, or to a new one.
    fn push(&mut self, x: T) {
        let c = self.len >> Self::BITS;
        if c == self.parts.len() {
            self.parts.push(Part {
                own: Vec::with_capacity(Self::CAP),
                shared: None,
            });
        } else if self.parts[c].shared.is_some() {
            self.unshare(c);
        }
        self.parts[c].own.push(x);
        self.own += 1;
        self.len += 1;
    }
}

impl<T> Chunks<T> {
    pub fn len(&self) -> usize {
        self.flat.len() + self.table.as_ref().map_or(0, |t| t.len)
    }

    #[inline]
    pub fn get(&self, i: usize) -> &T {
        match self.flat.get(i) {
            Some(x) => x,
            None => self.chunked(i),
        }
    }

    /// Element `i` past the flat ones: in a chunk once shared, else out of bounds. Out of line:
    /// inlined, it made `weir test tests/std/buf_sort.weir`, which shares nothing, run 1.8
    /// percent more instructions.
    #[inline(never)]
    fn chunked(&self, i: usize) -> &T {
        match &self.table {
            Some(t) => t.get(i),
            None => &self.flat[i],
        }
    }

    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &T> + Clone + '_ {
        let parts = self.table.iter().flat_map(|t| t.parts.iter());
        (self.flat.iter()).chain(parts.flat_map(Part::items))
    }

    /// What a copy made after a `share` keeps alive alone once this vector moves on
    /// (`interp::M::bytes`): the chunks it owns, which the share hands the copy (its flat
    /// elements as the chunks the share makes of them), and the shared ones nothing else holds,
    /// each with its `Arc` header and what `owned` counts its elements own, and its chunk
    /// table, which the copy allocates. Another shared chunk is an earlier copy's, which holds
    /// it too. A container the share leaves flat is the copy's own copy of it.
    pub fn kept_bytes(&self, owned: impl Fn(&T) -> usize) -> usize {
        use std::mem::{size_of, size_of_val};
        if self.whole(&owned) {
            return size_of_val(&self.flat[..]) + self.flat.iter().map(&owned).sum::<usize>();
        }
        let header = size_of::<Vec<T>>() + 2 * size_of::<usize>();
        let chunk = |v: &Vec<T>| {
            header + v.capacity() * size_of::<T>() + v.iter().map(&owned).sum::<usize>()
        };
        let parts = self.table.as_ref().map_or(&[][..], |t| &t.parts[..]);
        let alone: usize = (parts.iter())
            .map(|p| match &p.shared {
                None => chunk(&p.own),
                Some(s) if Rc::strong_count(s) == 1 => chunk(s),
                Some(_) => 0,
            })
            .sum();
        let flat = self.flat.len().div_ceil(Table::<T>::CAP);
        let made = flat * (header + Table::<T>::CAP * size_of::<T>())
            + self.flat.iter().map(&owned).sum::<usize>();
        let table = size_of::<Table<T>>() + (parts.len() + flat) * size_of::<Part<T>>();
        alone + made + table
    }

    /// What it holds as part of an element (a slot table's wakers), which no share chunks:
    /// its vector, and what `owned` counts each element owns.
    pub fn flat_bytes(&self, owned: impl Fn(&T) -> usize) -> usize {
        heap(&self.flat) + self.flat.iter().map(owned).sum::<usize>()
    }

    /// What a copy of it costs, in elements (`interp::M::elements`): its elements, when the
    /// copy copies it whole (`whole`); else a count per chunk, those its flat elements make at
    /// their first share included, and the elements of the chunks made or copied since its
    /// last share, which its next write to one after the copy copies again.
    pub fn cost(&self, owned: impl Fn(&T) -> usize) -> usize {
        if self.whole(owned) {
            return self.flat.len();
        }
        let flat = self.flat.len().div_ceil(Table::<T>::CAP);
        flat + self.table.as_ref().map_or(0, |t| t.parts.len() + t.own)
    }

    /// Whether a share leaves it flat, for a copy to copy whole: never chunked yet, and its
    /// elements, with what they own, within `WHOLE_BYTES`.
    fn whole(&self, owned: impl Fn(&T) -> usize) -> bool {
        let mut bytes = 0;
        self.table.is_none()
            && self.flat.iter().all(|x| {
                bytes += std::mem::size_of::<T>() + owned(x);
                bytes <= WHOLE_BYTES
            })
    }

    /// Its elements, emptied with their capacity kept while they are flat, for a later run
    /// to reuse.
    pub fn take(&mut self) -> Vec<T> {
        self.table = None;
        self.flat.clear();
        std::mem::take(&mut self.flat)
    }
}

impl<T: Clone> Chunks<T> {
    #[inline]
    pub fn get_mut(&mut self, i: usize) -> &mut T {
        if i < self.flat.len() {
            return &mut self.flat[i];
        }
        self.chunked_mut(i)
    }

    /// `chunked`, for a write.
    #[inline(never)]
    fn chunked_mut(&mut self, i: usize) -> &mut T {
        match &mut self.table {
            Some(t) => t.get_mut(i),
            None => &mut self.flat[i],
        }
    }

    pub fn push(&mut self, x: T) {
        match &mut self.table {
            None => self.flat.push(x),
            Some(t) => t.push(x),
        }
    }

    /// Shares every chunk it owns, its flat elements chunked first, so a copy made now shares
    /// them and the first later write to one, by either, copies it; a container small enough
    /// to copy whole (`whole`, with what `owned` counts) stays flat.
    pub fn share(&mut self, owned: impl Fn(&T) -> usize) {
        if self.whole(owned) {
            return;
        }
        let t = self.table.get_or_insert_with(|| {
            Box::new(Table {
                parts: Vec::new(),
                len: 0,
                own: 0,
            })
        });
        for x in std::mem::take(&mut self.flat) {
            t.push(x);
        }
        for p in &mut t.parts {
            if p.shared.is_none() {
                p.shared = Some(Rc::new(std::mem::take(&mut p.own)));
            }
        }
        t.own = 0;
    }
}

impl<T> From<Vec<T>> for Chunks<T> {
    fn from(flat: Vec<T>) -> Self {
        Chunks { flat, table: None }
    }
}

impl<T> Default for Chunks<T> {
    fn default() -> Self {
        Vec::new().into()
    }
}

/// A map's first share makes it a base only once it holds this many keys: a smaller one costs
/// a copy less than the probe more its lookups pay over a base (echo's 943 keys, 1.3 percent
/// more instructions; docs/research/explore-checkpoints.md §11).
const LAYERS: usize = 4096;

/// An overlay folds into a new base at a share once it holds this share of the base's keys:
/// each copy copies the overlay, and a fold copies the base (docs/research/explore-checkpoints.md
/// §11).
const FOLD: usize = 4;

/// A map copies share (`share`), as `Chunks` is a vector: one map, copied whole, until a share
/// finds it holding `LAYERS` keys, then a base behind an `Arc`, which a copy shares and nothing
/// writes, under an overlay of the keys added since, which a copy copies. A share folds the
/// overlay into a new base once it holds a `FOLD`th of the base's keys, the only copy of the
/// base; a key in the base costs one probe more while an overlay exists.
#[derive(Clone)]
pub(crate) struct Layered<K, V> {
    over: IdMap<K, V>,
    base: Option<Rc<IdMap<K, V>>>,
}

impl<K: std::hash::Hash + Eq + Copy, V: Copy> Layered<K, V> {
    pub fn new(map: IdMap<K, V>) -> Self {
        Layered {
            over: map,
            base: None,
        }
    }

    /// The value of `k`, `v` inserted first when it has none.
    #[inline]
    pub fn get_or_insert(&mut self, k: K, v: V) -> V {
        let Layered { over, base } = self;
        match base {
            None => *over.entry(k).or_insert(v),
            Some(base) => Self::layered(over, base, k, v),
        }
    }

    /// `get_or_insert` once shared: the overlay, then the base, then a new key in the overlay.
    #[inline(never)]
    fn layered(over: &mut IdMap<K, V>, base: &IdMap<K, V>, k: K, v: V) -> V {
        if let Some(&x) = over.get(&k).or_else(|| base.get(&k)) {
            return x;
        }
        over.insert(k, v);
        v
    }

    /// Whether a share now makes a new base: of its map, once it holds `LAYERS` keys, then of
    /// the base and the overlay, once the overlay holds a `FOLD`th of the base's keys.
    fn folds(&self) -> bool {
        match &self.base {
            None => self.over.len() >= LAYERS,
            Some(b) => !self.over.is_empty() && self.over.len() * FOLD >= b.len(),
        }
    }

    /// Readies it for a copy made next to share: its map becomes the base at the first share
    /// that finds `LAYERS` keys in it, and an overlay holding a `FOLD`th of the base's keys is
    /// folded into a new base, made in place when nothing else holds the old one.
    pub fn share(&mut self) {
        if !self.folds() {
            return;
        }
        let over = std::mem::take(&mut self.over);
        match &mut self.base {
            None => self.base = Some(Rc::new(over)),
            Some(b) => {
                let b = Rc::make_mut(b);
                b.reserve(over.len());
                b.extend(over);
            }
        }
    }

    /// What a copy made after a `share` keeps alive alone once this map moves on
    /// (`Chunks::kept_bytes`'s rule): the base the share makes, or the base nothing else
    /// holds, and the map or overlay, which the copy copies. A hash table of `b` buckets holds
    /// `7b/8` keys, and allocates a control byte a bucket.
    pub fn kept_bytes(&self) -> usize {
        use std::mem::size_of;
        let table = |buckets: usize| buckets * (size_of::<(K, V)>() + 1);
        let buckets = |m: &IdMap<K, V>| m.capacity() * 8 / 7;
        let made = size_of::<IdMap<K, V>>() + 2 * size_of::<usize>();
        match &self.base {
            None if self.folds() => made + table(buckets(&self.over)),
            None => table(buckets(&self.over)),
            Some(b) if self.folds() => {
                let need = (b.len() + self.over.len()) * 8 / 7;
                made + table(buckets(b).max(need.next_power_of_two()))
            }
            Some(b) => {
                let alone = Rc::strong_count(b) == 1;
                table(buckets(&self.over)) + if alone { made + table(buckets(b)) } else { 0 }
            }
        }
    }

    /// Its map, emptied with its capacity kept while it has no base, for a later run to reuse.
    pub fn take(&mut self) -> IdMap<K, V> {
        self.base = None;
        self.over.clear();
        std::mem::take(&mut self.over)
    }
}

/// A state container whose element accesses are recorded in the running footprint. Element
/// accesses go through `Index`/`IndexMut`, and whole-container scans through `iter`, so the
/// compiler finds every recorded access site. Its elements are `Chunks`, which copies of the
/// machine share (`share`).
#[derive(Clone)]
pub(crate) struct Tracked<T> {
    items: Chunks<T>,
    field: Field,
    log: Rc<Log>,
    /// The running transition's epoch and the first index it appended: elements from there on
    /// are its own, which no other transition has seen.
    fresh: Cell<Option<(u64, usize)>>,
}

impl<T> Tracked<T> {
    pub fn len(&self) -> usize {
        self.log.touch(Key::Len(self.field), Touch::Read);
        self.items.len()
    }

    /// Every element, unrecorded: for an observer outside the run (the conformance walk,
    /// `crate::conform`), whose reads no transition makes.
    pub fn untracked(&self) -> impl Iterator<Item = &T> {
        self.items.iter()
    }

    /// Element `i`, unrecorded: for a part of it fixed at its making (an instance's kind or
    /// effect), which no transition changes, or for an observer outside the run.
    #[inline]
    pub fn peek(&self, i: usize) -> &T {
        self.items.get(i)
    }

    /// Whether the running transition appended element `i`: then no transition it could be
    /// reordered with can reach it, and its index is not stable across reorderings anyway.
    pub fn own(&self, i: usize) -> bool {
        matches!(self.fresh.get(), Some((e, from)) if e == self.log.epoch() && i >= from)
    }

    /// Records an access to element `i`, unless the running transition made it (`own`).
    #[inline]
    fn touch_at(&self, i: usize, a: Touch) {
        if self.log.on && !self.own(i) {
            self.log.touch(Key::At(self.field, i), a);
        }
    }

    /// Reads the length and every element.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &T> + Clone + '_ {
        self.touch_reads();
        self.items.iter()
    }

    /// Records a write to element `i` made through `raw_mut`.
    pub fn note_write(&self, i: usize) {
        self.touch_at(i, Touch::Write);
    }

    /// Records a read of element `i` whose value the caller does not take now, but whose order
    /// against the element's updates decides a later answer (a borrow taken before or after a
    /// clause entry).
    pub fn note_read(&self, i: usize) {
        self.touch_at(i, Touch::Read);
    }

    fn touch_reads(&self) {
        if !self.log.on {
            return;
        }
        self.log.touch(Key::Len(self.field), Touch::Read);
        for i in 0..self.items.len() {
            self.touch_at(i, Touch::Read);
        }
    }

    /// The items, emptied with their capacity kept while flat (`Chunks::take`), for a later run
    /// to reuse; records nothing.
    pub fn take(&mut self) -> Vec<T> {
        self.items.take()
    }

    /// `Chunks::flat_bytes` of its elements, with what each owns: a container inside an element.
    pub fn held(&self) -> usize
    where
        T: Owns,
    {
        self.items.flat_bytes(T::owned)
    }
}

impl<T: Clone> Tracked<T> {
    pub fn new(field: Field, log: &Rc<Log>, items: Vec<T>) -> Self {
        Tracked {
            items: items.into(),
            field,
            log: log.clone(),
            fresh: Cell::new(None),
        }
    }

    /// Appends `x` and returns its index. An allocating field appends without fixing the
    /// index: ids are opaque, so two appends commute (decision 403).
    pub fn push(&mut self, x: T) -> usize {
        let i = self.items.len();
        if self.field.allocates() {
            let epoch = self.log.epoch();
            if !matches!(self.fresh.get(), Some((e, _)) if e == epoch) {
                self.fresh.set(Some((epoch, i)));
            }
            self.log.touch(Key::Len(self.field), Touch::Append);
        } else {
            self.log.touch(Key::Len(self.field), Touch::Write);
            self.log.touch(Key::At(self.field, i), Touch::Write);
        }
        self.items.push(x);
        i
    }

    /// `push` of the element `f` builds from the index it will have.
    pub fn push_with(&mut self, f: impl FnOnce(usize) -> T) -> usize {
        let x = f(self.items.len());
        self.push(x)
    }

    /// Mutable access without recording, for scheduler state that no other transition
    /// observes; the caller records any write that others do observe with `note_write`.
    #[inline]
    pub fn raw_mut(&mut self, i: usize) -> &mut T {
        self.items.get_mut(i)
    }

    /// Mutable access to element `i` for an update that commutes with every other such update
    /// and reads nothing (a counter's increment): recorded as an append.
    pub fn commuting_mut(&mut self, i: usize) -> &mut T {
        self.touch_at(i, Touch::Append);
        self.items.get_mut(i)
    }

    /// The parts of element `i`, which record their own accesses: recorded as a read of the
    /// element, whose other state the parts cannot reach.
    pub fn parts_mut(&mut self, i: usize) -> &mut T::Parts
    where
        T: Parts,
    {
        self.touch_at(i, Touch::Read);
        self.items.get_mut(i).parts()
    }
}

impl<T> Index<usize> for Tracked<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        self.touch_at(i, Touch::Read);
        self.items.get(i)
    }
}

impl<T: Clone> IndexMut<usize> for Tracked<T> {
    fn index_mut(&mut self, i: usize) -> &mut T {
        self.touch_at(i, Touch::Write);
        self.items.get_mut(i)
    }
}

/// The bits of an `Arena` id below its slot's generation. A host narrower than 64 bits keeps
/// no generations and reuses no slot.
const SLOT_BITS: u32 = if usize::BITS >= 64 { 32 } else { usize::BITS };
const SLOT_MASK: usize = if SLOT_BITS == usize::BITS {
    usize::MAX
} else {
    (1 << SLOT_BITS) - 1
};
const RECYCLES: bool = SLOT_BITS < usize::BITS;

/// One slot of an `Arena`: its occupant, the generation it is in, and the occupant before it,
/// whose tombstone a stale id still reads.
#[derive(Clone)]
pub(crate) struct ArenaSlot<T> {
    round: u32,
    /// On the free list, waiting for a `push` to reuse it.
    freed: bool,
    cur: T,
    prev: Option<T>,
}

/// A `Tracked` whose ended elements give their slot back (`free`), so a run that ends what it
/// makes holds as many slots as it ever held live elements at once, not one per element made.
/// An id is a slot and its generation: a stale id, whose slot was reused, never reaches the new
/// occupant, it reads the slot's previous occupant, which ended, so a monitor still finds an
/// access through it dead and a second end of it changes nothing live. Only one previous
/// occupant is kept, so an id two generations stale reads another ended element than its own,
/// and a monitor's message would name that one: slots are reused only with `recycle`, a run of
/// a checked program, where nothing reaches an ended element but a second end (decision 4444).
/// Nor are they while a footprint is recorded: under sleep sets a reused slot would make two
/// allocations that commute today conflict, and the ids stay the append order `Tracked` gives.
#[derive(Clone)]
pub(crate) struct Arena<T> {
    items: Tracked<ArenaSlot<T>>,
    free: Vec<usize>,
    /// Elements made so far: what the next one's id would be with no slot reused, the number
    /// a trace shows for it.
    made: usize,
    /// Whether `free` gives slots back.
    recycle: bool,
}

impl<T: Clone> Arena<T> {
    pub fn new(field: Field, log: &Rc<Log>, items: Vec<ArenaSlot<T>>, recycle: bool) -> Self {
        Arena {
            items: Tracked::new(field, log, items),
            free: Vec::new(),
            made: 0,
            recycle,
        }
    }

    /// Stores `x` in a freed slot, else appends it, and returns its id.
    pub fn push(&mut self, x: T) -> usize {
        self.made += 1;
        if let Some(slot) = self.free.pop() {
            let e = self.items.raw_mut(slot);
            e.round += 1;
            e.freed = false;
            e.prev = Some(std::mem::replace(&mut e.cur, x));
            return Self::id(slot, e.round);
        }
        self.items.push(ArenaSlot {
            round: 0,
            freed: false,
            cur: x,
            prev: None,
        })
    }

    /// Element `id` ended: no access may reach it as live again, so a later `push` may reuse
    /// its slot. A stale or already freed id frees nothing.
    pub fn free(&mut self, id: usize) {
        if !RECYCLES || !self.recycle || self.items.log.on {
            return;
        }
        let (slot, round) = Self::slot(id);
        let e = self.items.raw_mut(slot);
        if e.round == round && !e.freed && round < u32::MAX {
            e.freed = true;
            self.free.push(slot);
        }
    }
}

impl<T> Arena<T> {
    #[inline]
    fn slot(id: usize) -> (usize, u32) {
        let round = if RECYCLES {
            (id >> (SLOT_BITS % usize::BITS)) as u32
        } else {
            0
        };
        (id & SLOT_MASK, round)
    }

    fn id(slot: usize, round: u32) -> usize {
        slot | ((round as usize) << (SLOT_BITS % usize::BITS))
    }

    /// How many elements were made so far.
    pub fn made(&self) -> usize {
        self.made
    }

    /// How many slots it holds, live or not.
    #[cfg(test)]
    pub fn slots(&self) -> usize {
        self.items.items.len()
    }

    /// `Tracked::own` of `id`'s slot.
    pub fn own(&self, id: usize) -> bool {
        self.items.own(Self::slot(id).0)
    }

    /// `Tracked::note_write` of `id`'s slot.
    pub fn note_write(&self, id: usize) {
        self.items.note_write(Self::slot(id).0);
    }

    /// Element `id`, unrecorded (`Tracked::peek`).
    pub fn peek(&self, id: usize) -> &T {
        let (slot, round) = Self::slot(id);
        Self::pick(self.items.peek(slot), round)
    }

    #[inline(always)]
    fn pick(e: &ArenaSlot<T>, round: u32) -> &T {
        if e.round == round {
            &e.cur
        } else {
            Self::stale(e)
        }
    }

    /// The tombstone a stale id reads: the slot's previous occupant, which ended.
    #[cold]
    #[inline(never)]
    fn stale(e: &ArenaSlot<T>) -> &T {
        e.prev.as_ref().expect("a stale id names a reused slot")
    }

    #[cold]
    #[inline(never)]
    fn stale_mut(e: &mut ArenaSlot<T>) -> &mut T {
        e.prev.as_mut().expect("a stale id names a reused slot")
    }

    /// The slots, emptied with their capacity kept while flat, for a later run to reuse;
    /// records nothing.
    pub fn take(&mut self) -> Vec<ArenaSlot<T>> {
        self.free.clear();
        self.items.take()
    }
}

impl<T> Index<usize> for Arena<T> {
    type Output = T;
    #[inline(always)]
    fn index(&self, id: usize) -> &T {
        let (slot, round) = Self::slot(id);
        self.items.touch_at(slot, Touch::Read);
        Self::pick(self.items.peek(slot), round)
    }
}

impl<T: Clone> IndexMut<usize> for Arena<T> {
    #[inline(always)]
    fn index_mut(&mut self, id: usize) -> &mut T {
        let (slot, round) = Self::slot(id);
        self.items.touch_at(slot, Touch::Write);
        let e = self.items.raw_mut(slot);
        if e.round == round {
            &mut e.cur
        } else {
            Self::stale_mut(e)
        }
    }
}

/// What an element owns beside itself, in bytes, as its copy would allocate it
/// (`Chunks::kept_bytes`); nothing unless it says so.
pub(crate) trait Owns {
    fn owned(&self) -> usize {
        0
    }
}

/// The bytes `v` holds on the heap: its capacity's.
pub(crate) fn heap<T>(v: &Vec<T>) -> usize {
    v.capacity() * std::mem::size_of::<T>()
}

impl Owns for u64 {}
impl Owns for i64 {}
impl Owns for usize {}
impl Owns for Option<bool> {}
impl Owns for Vec<u64> {
    fn owned(&self) -> usize {
        heap(self)
    }
}

impl<T: Owns> Owns for ArenaSlot<T> {
    fn owned(&self) -> usize {
        self.cur.owned() + self.prev.as_ref().map_or(0, T::owned)
    }
}

impl<T: Owns> Owns for (usize, T) {
    fn owned(&self) -> usize {
        self.1.owned()
    }
}

/// A container whose chunks explore's checkpoints share (`Chunks`): `interp::M::chunked`
/// lists the machine's.
pub(crate) trait Chunked {
    /// `Chunks::share`.
    fn share(&mut self);
    /// `Chunks::cost`.
    fn cost(&self) -> usize;
    /// `Chunks::kept_bytes`, with what its elements own.
    fn kept(&self) -> usize;
}

impl<T: Owns + Clone> Chunked for Tracked<T> {
    fn share(&mut self) {
        self.items.share(T::owned);
    }
    fn cost(&self) -> usize {
        self.items.cost(T::owned)
    }
    fn kept(&self) -> usize {
        self.items.kept_bytes(T::owned)
    }
}

impl<T: Owns + Clone> Chunked for Arena<T> {
    fn share(&mut self) {
        self.items.share();
    }
    fn cost(&self) -> usize {
        self.items.cost()
    }
    fn kept(&self) -> usize {
        self.items.kept()
    }
}

/// A total map from small ids to values, each id one resource. An id never written holds
/// `T::default()`, so growing the storage changes no value and is no access.
#[derive(Clone)]
pub(crate) struct Total<T> {
    items: Vec<T>,
    field: Field,
    log: Rc<Log>,
}

impl<T: Default> Total<T> {
    pub fn new(field: Field, log: &Rc<Log>) -> Self {
        Total {
            items: Vec::new(),
            field,
            log: log.clone(),
        }
    }

    pub fn get_mut(&mut self, i: usize) -> &mut T {
        self.log.touch(Key::At(self.field, i), Touch::Write);
        if i >= self.items.len() {
            self.items.resize_with(i + 1, T::default);
        }
        &mut self.items[i]
    }

    /// Id `i`'s value, `None` while it was never written (it holds `T::default()`).
    pub fn read(&self, i: usize) -> Option<&T> {
        self.log.touch(Key::At(self.field, i), Touch::Read);
        self.items.get(i)
    }
}

impl<T: Copy + Default> Total<T> {
    pub fn get(&self, i: usize) -> T {
        self.read(i).copied().unwrap_or_default()
    }

    /// The values of ids `0..n`, each read.
    pub fn first(&self, n: usize) -> impl Iterator<Item = T> + '_ {
        (0..n).map(|i| self.get(i))
    }
}

/// An element whose mutable state is containers that record their own accesses (`Tracked`,
/// `Queue`, `Res`), so updating one part is no access of the others.
pub(crate) trait Parts {
    type Parts;
    fn parts(&mut self) -> &mut Self::Parts;
}

/// A FIFO queue whose elements are resources named by their position in the push order, so a
/// pop of an element pushed by an earlier transition commutes with a push: neither moves the
/// other's end. A pop that finds the queue empty reads both ends.
#[derive(Clone)]
pub(crate) struct Queue<T> {
    items: VecDeque<T>,
    /// Pushes so far: the position the next push takes.
    tail: usize,
    field: Field,
    log: Rc<Log>,
}

impl<T> Queue<T> {
    pub fn new(field: Field, log: &Rc<Log>) -> Self {
        Queue {
            items: VecDeque::new(),
            tail: 0,
            field,
            log: log.clone(),
        }
    }

    pub fn push_back(&mut self, x: T) {
        self.log.touch(Key::Len(self.field), Touch::Write);
        self.log.touch(Key::At(self.field, self.tail), Touch::Write);
        self.tail += 1;
        self.items.push_back(x);
    }

    pub fn pop_front(&mut self) -> Option<T> {
        let at = self.tail - self.items.len();
        let x = self.items.pop_front();
        if x.is_some() {
            self.log.touch(Key::Head(self.field), Touch::Write);
            self.log.touch(Key::At(self.field, at), Touch::Write);
        } else {
            self.ends_read();
        }
        x
    }

    pub fn is_empty(&self) -> bool {
        self.ends_read();
        self.items.is_empty()
    }

    fn ends_read(&self) {
        self.log.touch(Key::Head(self.field), Touch::Read);
        self.log.touch(Key::Len(self.field), Touch::Read);
    }
}

/// One resource, read or written whole.
#[derive(Clone)]
pub(crate) struct Res<T> {
    val: T,
    key: Key,
    log: Rc<Log>,
}

impl<T> Res<T> {
    pub fn new(val: T, key: Key, log: &Rc<Log>) -> Self {
        Res {
            val,
            key,
            log: log.clone(),
        }
    }

    pub fn get(&self) -> &T {
        self.log.touch(self.key, Touch::Read);
        &self.val
    }

    pub fn get_mut(&mut self) -> &mut T {
        self.log.touch(self.key, Touch::Write);
        &mut self.val
    }
}

/// A scheduling point's continue transition, kept across the runs of one `explore`: its
/// footprint, which is the same in every run that reaches the point.
pub(crate) struct Continue {
    pub at: usize,
    fp: Footprint,
}

/// The sleep state of one run.
pub(crate) struct Sleep<'a> {
    /// One continue transition per scheduling point, sorted by `at`.
    table: &'a mut Vec<Continue>,
    /// Threads that may not be switched to yet, with the footprint of their continuation.
    asleep: Vec<(usize, Footprint)>,
    /// The table entry of the scheduling point whose continue transition is running, if one is.
    cont: Option<usize>,
}

impl<'a> Sleep<'a> {
    pub fn new(table: &'a mut Vec<Continue>) -> Self {
        Sleep {
            table,
            asleep: Vec::new(),
            cont: None,
        }
    }

    /// Ends the running transition with footprint `fp`: sleepers it conflicts with wake, and
    /// it joins its scheduling point's continuation.
    pub fn end(&mut self, fp: &Footprint) {
        if fp.costly() {
            self.asleep.clear();
        } else {
            self.asleep.retain(|(_, a)| !a.conflicts(fp));
        }
        if let Some(i) = self.cont.take() {
            self.table[i].fp.merge(fp);
        }
    }

    /// Whether thread `sim` may not be switched to at this point.
    pub fn is_asleep(&self, sim: usize) -> bool {
        self.asleep.iter().any(|(t, _)| *t == sim)
    }

    /// The continue transition of scheduling point `at` starts running.
    pub fn start_continue(&mut self, at: usize) {
        let i = match self.find(at) {
            Ok(i) => i,
            Err(i) => {
                let fp = Footprint::default();
                self.table.insert(i, Continue { at, fp });
                i
            }
        };
        self.cont = Some(i);
    }

    /// The running thread `cur` is switched away from at point `at`: its continue transition
    /// sleeps, unless that transition spent a device budget. A point with no recorded
    /// continuation sleeps nothing, which only prunes less.
    pub fn switch_from(&mut self, at: usize, cur: usize) {
        if let Ok(i) = self.find(at)
            && !self.table[i].fp.costly()
        {
            self.asleep.push((cur, self.table[i].fp.clone()));
        }
    }

    fn find(&self, at: usize) -> Result<usize, usize> {
        self.table.binary_search_by_key(&at, |e| e.at)
    }
}
