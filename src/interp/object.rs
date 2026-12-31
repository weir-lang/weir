//! The store's records: places and their paths, cells, objects, and the access a reference
//! carries (`Access`, `Zone`, `Insts`), with the operations that keep their own invariants;
//! and the atomic and mutex cells. They name no `M`: `place.rs` walks and writes them.

use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Root {
    Cell(Id),
    Obj(Id),
    Inst(Id),
    /// Slot `.1` of raw allocation `.0`: a borrow made by `ptr_ref`/`ptr_mut` (WP3.5a).
    Raw(Id, usize),
    /// Slots `.1 .. .1 + .2` of raw allocation `.0`: a view made by `ptr_slice`/`ptr_slice_mut`
    /// (WP3.7). The view is metadata: its elements are reached through `slice_ptr`.
    RawSlice(Id, usize, usize),
}

/// One step of a place's path below its root.
#[derive(Clone, Copy, Debug)]
pub(super) enum PathStep<'p> {
    /// A struct or handler-state field, by name: the declaration gives its index.
    Field(&'p str),
    /// Payload `.1` of variant `.0`: a by-borrow binder, valid while that variant is held.
    Payload(&'p VariantDecl, usize),
    /// Element `.0` of an inline array (`array_ref`, `array_mut`, R-Array): its field `.0`.
    Elem(usize),
    /// `*e`: through a reference, or into an `Rc`.
    Deref,
    /// The value an `Rc` or a region cell holds.
    Content,
}

impl fmt::Display for PathStep<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PathStep::Field(n) => f.write_str(n),
            PathStep::Payload(v, i) => write!(f, "{}:{i}", v.name),
            PathStep::Elem(i) => write!(f, "[{i}]"),
            PathStep::Deref => f.write_str("*"),
            PathStep::Content => f.write_str("0"),
        }
    }
}

/// A place: a root and the steps below it. `via` is the provenance tag of the reference the
/// place was reached through, for the `noalias` monitor (`alias.rs`, core.md §8.24): 0 for a
/// place no tracked reference leads to, `alias::UNKNOWN` for one a raw pointer does.
#[derive(Clone, Debug)]
pub(super) struct Place<'p> {
    pub(super) root: Root,
    pub(super) path: Vec<PathStep<'p>>,
    pub(super) via: u64,
}

impl<'p> Place<'p> {
    pub(super) fn at(root: Root) -> Self {
        Place {
            root,
            path: Vec::new(),
            via: 0,
        }
    }
    pub(super) fn with(mut self, s: PathStep<'p>) -> Self {
        self.path.push(s);
        self
    }
    pub(super) fn then(&self, rest: &[PathStep<'p>]) -> Self {
        let mut path = Vec::with_capacity(self.path.len() + rest.len());
        path.extend_from_slice(&self.path);
        path.extend_from_slice(rest);
        Place {
            root: self.root,
            path,
            via: self.via,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Slot {
    Cell(Id),
    Field(Id, usize),
    Inst(Id, usize),
    /// A whole object reached through a `Ref`.
    Whole(Id),
    /// Slot `.1` of raw allocation `.0`, initialised (`Raw` slots are checked by `raw_init`).
    Raw(Id, usize),
    /// A raw slice view (`Root::RawSlice`): its range, with no value of its own.
    RawSlice(Id, usize, usize),
    /// The `len` of a raw slice view: a `usize` read, not a slot.
    Len(usize),
}

#[derive(Clone)]
pub(super) struct Cell<'p> {
    pub(super) name: &'p str,
    pub(super) val: Option<Value<'p>>,
    pub(super) live: bool,
    /// The write stamp of the last write of its value (frozen-referent, `M::stamp_write`).
    pub(super) stamp: u64,
}

/// What an object is: a read finds its declaration without a name lookup.
#[derive(Clone, Copy)]
pub(super) enum ObjKind<'p> {
    Struct(&'p StructDecl),
    /// An enum value holding variant `.1`.
    Variant(&'p EnumDecl, &'p VariantDecl),
    /// The cell of an `rc(v)` or `arc(v)`.
    Rc(Count),
    /// The storage `alloc_ref` or `gen_new` gives a value that is not a struct.
    Cell,
    /// The box of a `dyn[c]` closure: field 0 is the closure, whose environment holds its
    /// captures by value; the rest are the boxes it captured, which destroying it destroys.
    Dyn,
    /// An inline array `Array[n] T` (R-Array): its `n` elements in index order, each of layout
    /// `(.0, .1)`, `T`'s (`Index::layout`) as the check recorded `T` where the array is made
    /// (`Index::array_elem`), since a run knows no expression's type; held as `.2` says.
    Array(usize, usize, Store),
}

/// How an array holds its elements (R-Array; decision 12554): an `Array[n] u8` as its bytes, in
/// `Obj::bytes`, every other as values, its `fields`. Which is representation only: an element
/// reads as the same value either way (`Obj::elem`), and a store that cannot hold a write turns
/// into values (`Obj::set_elem`). A copy, the byte built-ins, a whole access, `simd_from_array`
/// and a frozen constant read a byte store's bytes at once.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Store {
    Fields,
    Bytes,
}

/// The name of every cell that holds a static (`M::static_place`).
pub(super) static STATIC_CELL: &str = "a constant's static";

/// Which constant a static holds (`M::static_place`): a `const`, by name, the empty array of
/// elements of one layout and store, or the constant written at an expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Static<'p> {
    Const(&'p str),
    Empty((usize, usize), Store),
    Written(ExprId),
}

impl Store {
    /// The store of an array of element type `t`: bytes for `u8`.
    pub(super) fn of(t: &Ty) -> Store {
        match t {
            Ty::Fixed(IntTy::U8) => Store::Bytes,
            _ => Store::Fields,
        }
    }
}

/// The value a `u8` element held as a byte lends (`Obj::elem`): byte `b`'s `Value::Fixed`.
static BYTE_VALS: std::sync::LazyLock<[Value<'static>; 256]> = std::sync::LazyLock::new(|| {
    std::array::from_fn(|b| Value::Fixed(crate::syntax::IntTy::U8, b as i128))
});

impl<'p> ObjKind<'p> {
    /// The type name steps and messages show.
    pub(super) fn name(self) -> &'p str {
        match self {
            ObjKind::Struct(s) => &s.name,
            ObjKind::Variant(e, _) => &e.name,
            ObjKind::Rc(Count::Plain) => "<rc>",
            ObjKind::Rc(Count::Atomic) => "<arc>",
            ObjKind::Cell => "<cell>",
            ObjKind::Dyn => "<dyn>",
            ObjKind::Array(..) => "Array",
        }
    }
}

/// Whether an object still owns its contents.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ObjState {
    Live,
    /// `forget`/`discard` gave up ownership: region release no longer counts it as live.
    Leaked,
    /// Its destructor ran, or a consumer took its contents (`match`, an unwrap, `gen_free`).
    Destroyed,
    /// Its storage ended without a destructor, which it did not need, and its contents are
    /// freed (`M::end_storage`): an access through a stale borrow is reported by the monitor
    /// of what ended it.
    Ended(Monitor),
}

#[derive(Clone)]
pub(super) struct Obj<'p> {
    pub(super) kind: ObjKind<'p>,
    pub(super) targs: Vec<Ty>,
    /// Struct fields in declaration order, variant payloads, or an `Rc`'s or cell's value.
    pub(super) fields: Vec<Option<Value<'p>>>,
    pub(super) region: Option<Id>,
    pub(super) boxed: bool,
    state: ObjState,
    /// An `Rc` cell's live handles; zero for every other kind.
    pub(super) count: usize,
    /// What an `Arc` cell's decrements released so far, which its last one acquires (the
    /// data-race monitor; decision 775); empty for every other kind.
    pub(super) released: race::Clock,
    /// Creator thread of non-portable state (migration monitor).
    pub(super) thread: Option<Thread>,
    /// An array's elements held as bytes (`Store::Bytes`); empty for every other object.
    pub(super) bytes: Vec<u8>,
    /// What its contents count against `MAX_MEMORY` until they are freed.
    pub(super) charged: usize,
    /// A box's, `Rc` cell's or pool node's bytes: where its `alloc` placed it.
    pub(super) storage: Option<Lease>,
    /// The number a trace shows for it: how many objects the run made before it, whichever
    /// slot it reuses (`Arena`).
    pub(super) serial: usize,
    /// The write stamp of the last write anywhere inside it (frozen-referent), which a read of
    /// it whole through a shared borrow checks; and of each field, by index, once one is written.
    pub(super) inner: u64,
    pub(super) stamps: Vec<u64>,
    /// The latest write inside it when a shared borrow below it whole (an element's, a view's)
    /// was first made: until then an array's element stamps stay unrecorded, each read as its
    /// `inner`, and those unwritten since as this (`M::slot_stamp`).
    pub(super) lent: Option<u64>,
}

impl<'p> Obj<'p> {
    /// Has an array's elements' write stamps recorded from here on (`lent`).
    pub(super) fn record_elems(&mut self) {
        self.lent.get_or_insert(self.inner);
    }

    /// A live object of `kind` holding `fields`, the `serial`th made, counting `charged`
    /// against `MAX_MEMORY`.
    pub(super) fn new(
        kind: ObjKind<'p>,
        targs: Vec<Ty>,
        fields: Vec<Option<Value<'p>>>,
        thread: Option<Thread>,
        charged: usize,
        serial: usize,
    ) -> Self {
        Obj {
            kind,
            targs,
            fields,
            region: None,
            boxed: false,
            state: ObjState::Live,
            count: 0,
            released: Vec::new(),
            thread,
            bytes: Vec::new(),
            charged,
            storage: None,
            serial,
            inner: 0,
            stamps: Vec::new(),
            lent: None,
        }
    }

    /// The number of its fields, or of an array's elements.
    pub(super) fn arity(&self) -> usize {
        match self.kind {
            ObjKind::Array(_, _, Store::Bytes) => self.bytes.len(),
            _ => self.fields.len(),
        }
    }

    /// Field `i`, or element `i` of an array, if initialised: a byte held in the store lends
    /// the canonical value of that byte.
    pub(super) fn elem(&self, i: usize) -> Option<&Value<'p>> {
        match self.kind {
            ObjKind::Array(_, _, Store::Bytes) => {
                self.bytes.get(i).map(|&b| &BYTE_VALS[b as usize])
            }
            _ => self.fields.get(i).and_then(Option::as_ref),
        }
    }

    /// Sets field or element `i` to `v`, returning what it held. A byte store holds a `u8` (an
    /// unsuffixed literal's `Int` among them); anything else (an element left uninitialised by
    /// `destroy_raw`, or a raw write of another type through a view) turns it into values first,
    /// so what the store holds is only ever how it is held.
    pub(super) fn set_elem(&mut self, i: usize, v: Option<Value<'p>>) -> Option<Value<'p>> {
        let ObjKind::Array(size, align, Store::Bytes) = self.kind else {
            return std::mem::replace(&mut self.fields[i], v);
        };
        let b = match v {
            Some(Value::Fixed(IntTy::U8, b)) => b as u8,
            Some(Value::Int(b)) if (0..=255).contains(&b) => b as u8,
            _ => {
                self.fields = (self.bytes.drain(..))
                    .map(|b| Some(BYTE_VALS[b as usize].clone()))
                    .collect();
                self.kind = ObjKind::Array(size, align, Store::Fields);
                return std::mem::replace(&mut self.fields[i], v);
            }
        };
        let old = std::mem::replace(&mut self.bytes[i], b);
        Some(Value::Fixed(IntTy::U8, i128::from(old)))
    }

    /// The monitor a stale access reports, once its storage ended (`mark_ended`).
    pub(super) fn ended(&self) -> Option<Monitor> {
        match self.state {
            ObjState::Ended(m) => Some(m),
            _ => None,
        }
    }

    pub(super) fn live(&self) -> bool {
        self.state == ObjState::Live
    }

    pub(super) fn destroyed(&self) -> bool {
        self.state == ObjState::Destroyed
    }

    pub(super) fn mark_destroyed(&mut self) {
        self.state = ObjState::Destroyed;
    }

    /// `forget`/`discard`; a destroyed object stays destroyed, so later accesses still find
    /// its glue ran.
    pub(super) fn mark_leaked(&mut self) {
        if self.state == ObjState::Live {
            self.state = ObjState::Leaked;
        }
    }

    /// Its storage ends, `why` naming the monitor a stale access reports; a destroyed object
    /// stays destroyed.
    pub(super) fn mark_ended(&mut self, why: Monitor) {
        if self.state != ObjState::Destroyed {
            self.state = ObjState::Ended(why);
        }
    }

    /// It sits on storage `st`, where its `alloc` placed it: a pool node's object.
    pub(super) fn on_storage(&mut self, st: Lease) {
        self.storage = Some(st);
    }

    /// It is a box (`Box[r] T`, an `Rc` cell) on storage `st`.
    pub(super) fn boxed_on(&mut self, st: Lease) {
        self.boxed = true;
        self.on_storage(st);
    }

    /// Its storage, given back: none once taken, or for an object on none.
    pub(super) fn take_storage(&mut self) -> Option<Lease> {
        self.storage.take()
    }

    /// An `Rc` cell gets a handle.
    pub(super) fn add_handle(&mut self) {
        self.count += 1;
    }

    /// An `Rc` cell loses a handle; whether it was the last. An `Arc`'s decrement releases
    /// into the cell (native `fetch_sub` release) and its last one acquires every decrement
    /// before it (the acquire at zero), so the payload's glue runs after every other handle's
    /// uses on every thread (the data-race monitor `hb`; decision 775).
    pub(super) fn drop_handle(&mut self, hb: &mut Hb) -> bool {
        self.count -= 1;
        let last = self.count == 0;
        if matches!(self.kind, ObjKind::Rc(Count::Atomic)) {
            hb.release(&mut self.released);
            if last {
                hb.acquire(&self.released);
            }
        }
        last
    }

    /// Its contents are freed: its fields, whose values die with it, taken out, and what they
    /// counted against `MAX_MEMORY`, given back.
    pub(super) fn take_contents(&mut self) -> (Vec<Option<Value<'p>>>, usize) {
        let fields = std::mem::take(&mut self.fields);
        self.bytes = Vec::new();
        (fields, std::mem::take(&mut self.charged))
    }

    /// Whether its slot may be reused once its contents are freed: an inline struct, variant
    /// or array, in no region and on no storage of its own.
    pub(super) fn reusable(&self) -> bool {
        !self.boxed
            && self.region.is_none()
            && self.storage.is_none()
            && matches!(
                self.kind,
                ObjKind::Struct(_) | ObjKind::Variant(..) | ObjKind::Array(..)
            )
    }
}

impl crate::por::Owns for Obj<'_> {
    /// Its type arguments, its fields, an `Arc` cell's released clock, a `Bytes` object's bytes
    /// and its fields' write stamps.
    fn owned(&self) -> usize {
        use crate::por::heap;
        heap(&self.targs)
            + heap(&self.fields)
            + heap(&self.released)
            + heap(&self.bytes)
            + heap(&self.stamps)
    }
}

impl Value<'_> {
    /// The object `self` is: the one kind of value holding values in place, which the walks
    /// into a value's fields (`uninit_in`, `copy`, `held_access`) look through.
    pub(super) fn object(&self) -> Option<Id> {
        match *self {
            Value::Obj(o) => Some(o),
            Value::Rc(_)
            | Value::Cont(_)
            | Value::Queue(_)
            | Value::Owner(_)
            | Value::Atomic(_)
            | Value::Mutex(_)
            | Value::Slots(_)
            | Value::Fd(_)
            | Value::Group(..)
            | Value::Ptr { .. }
            | Value::Mem { .. }
            | Value::Uninit(_)
            | plain!() => None,
        }
    }
}

/// What a reference may do, when it was taken, and where its walk ended.
#[derive(Clone, Copy)]
pub(super) struct Access {
    /// `&mut T` and `Ref[r] T` may write.
    pub(super) write: bool,
    /// Whether it was made past a handle, whose storage no borrow freezes (frozen-referent).
    pub(super) past: Past,
    /// For `Past::State`, the instances of or through whose state it was made.
    pub(super) inst: Insts,
    /// Made while a `finally` ran above every clause on the stack, of or through the state of a
    /// `shared` instance (`M::in_finally`): the one borrow of such a state a `mut` field may lie
    /// under (R-SharedState clause 8), so `Fresh::Yes`.
    pub(super) fin: bool,
    /// The run's write stamp when it was taken, or that of the shared borrow whose frozen zone a
    /// shared one was taken in (`access_in`): frozen-referent's, and receiver-loan's, which
    /// compares it with the stamp of the instance's latest clause entry (`M::entered`).
    pub(super) epoch: u64,
}

impl Access {
    /// A reference no walk made (a static's bytes, a fresh region cell, a lease's block, a
    /// lock's payload): taken before any write, in no handle's storage.
    pub(super) fn unstamped(write: bool) -> Access {
        Access {
            write,
            past: Past::No,
            inst: Insts::NONE,
            fin: false,
            epoch: 0,
        }
    }
}

/// No instance, or one past `INTERNED` of them (`inst_id`), as `Insts` names it.
pub(super) const NO_INST: u32 = u32::MAX;

/// The bit of `Insts`' first word that makes the rest an index into `SETS`.
const INTERNED: u32 = 1 << 31;

/// Every set of three or more instances a run's `Insts` named, in the order first named, and
/// each one's index: process-wide and only growing, so an index names one set in every machine,
/// checkpoint and `explore` worker, and equal sets have equal indices.
type Sets = (
    Vec<std::sync::Arc<[u32]>>,
    std::collections::HashMap<std::sync::Arc<[u32]>, u32>,
);
static SETS: std::sync::LazyLock<std::sync::Mutex<Sets>> =
    std::sync::LazyLock::new(Default::default);

/// Instance `i` as `Insts` names it.
pub(super) fn inst_id(i: Id) -> u32 {
    u32::try_from(i)
        .ok()
        .filter(|&j| j < INTERNED)
        .unwrap_or(NO_INST)
}

/// The instances whose state a borrow was made of or through, or a walk passed (`Access::inst`,
/// `Zone::state`), distinct, in the order passed: one or two in place, the second `NO_INST` when
/// one; three or more as an index into `SETS` (`INTERNED`); `NONE` when none. `NONE` is never
/// fresh (`M::through`) and names no instance receiver-loan checks (`M::check_access`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Insts([u32; 2]);

impl Insts {
    pub(super) const NONE: Insts = Insts([NO_INST; 2]);

    pub(super) fn one(i: u32) -> Insts {
        Insts([i, NO_INST])
    }

    /// The set `SETS` holds at `self`'s index, if `self` is one.
    fn interned(self) -> Option<std::sync::Arc<[u32]>> {
        self.is_set().then(|| {
            let sets = SETS
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            sets.0[(self.0[0] & !INTERNED) as usize].clone()
        })
    }

    /// The `Insts` naming `ids`, three or more, distinct, in order: an index into `SETS`.
    fn of(ids: Vec<u32>) -> Insts {
        let set: std::sync::Arc<[u32]> = ids.into();
        let mut sets = SETS
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let (list, index) = &mut *sets;
        let k = *index.entry(set.clone()).or_insert_with(|| {
            list.push(set);
            u32::try_from(list.len() - 1).expect("fewer than 2^31 instance sets")
        });
        Insts([INTERNED | k, NO_INST])
    }

    /// Whether `self` is an index into `SETS`.
    fn is_set(self) -> bool {
        self.0[0] != NO_INST && self.0[0] & INTERNED != 0
    }

    /// The instances of `self` and then of `b`, each naming one or more (a walk's and a
    /// borrow's of or through handler state always do).
    fn and(self, b: Insts) -> Insts {
        if !self.is_set() && !b.is_set() {
            let mut out = self;
            for j in b.0 {
                if j == NO_INST || out.0.contains(&j) {
                    continue;
                }
                if out.0[1] != NO_INST {
                    return Insts::of(vec![out.0[0], out.0[1], j]).and(b);
                }
                out.0[1] = j;
            }
            return out;
        }
        let mut ids: Vec<u32> = self.ids().map(|i| i as u32).collect();
        let n = ids.len();
        for j in b.ids().map(|j| j as u32) {
            if !ids.contains(&j) {
                ids.push(j);
            }
        }
        if ids.len() == n {
            return self;
        }
        Insts::of(ids)
    }

    /// The instances named, none for `NONE`.
    pub(super) fn ids(self) -> impl Iterator<Item = usize> {
        let set = self.interned();
        let inline = if set.is_some() { Insts::NONE.0 } else { self.0 };
        let n = set.as_ref().map_or(0, |s| s.len());
        inline
            .into_iter()
            .take_while(|&i| i != NO_INST)
            .chain((0..n).map(move |k| set.as_ref().map_or(NO_INST, |s| s[k])))
            .map(|i| i as usize)
    }
}

/// Where in handler state a borrow made of or through it lies (`Past::State`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Lies {
    /// In storage no handle owns, reached through an `&mut` the state holds that was made
    /// outside it.
    Open,
    /// In the state's own storage: its fields and what its boxes hold (`Freeze::State`).
    Own,
    /// Past a handle the state holds (an `Rc`, a region cell, a pool node).
    Handle,
}

/// Where a borrow was made, for frozen-referent (`access_in`): the zone its walk ended in.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Past {
    /// In no handle's storage (`Freeze::Open`, `Freeze::Frozen`).
    No,
    /// Past an `Rc`, a region cell or a pool node, or from a pointer read past one
    /// (`Freeze::Handle`).
    Handle,
    /// Of handler state, or through it (`Zone::state`), and where.
    State(Lies),
}

/// Where a walk is, for frozen-referent: a shared borrow freezes what it reaches through `&mut`
/// and box steps (W-Type clause 15), but not what lies past a handle, which every copy of the
/// handle may write (R-Loan clauses 4 and 17).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Zone {
    pub(super) freeze: Freeze,
    /// The instances whose state the walk passed, or a borrow made of or through it, on its
    /// way. Another clause of a `shared` instance may write what its state reaches under a
    /// shared borrow of it (R-Loan clause 4): a borrow made here records the instances
    /// (`Past::State`) and freezes only until one of them enters a clause.
    pub(super) state: Option<Insts>,
}

/// What a walk is behind (`Zone::freeze`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Freeze {
    /// No shared borrow.
    Open,
    /// Inside what the shared borrow taken at write stamp `.0` freezes.
    Frozen(u64),
    /// Past a handle: an `Rc`'s, region cell's or pool node's contents. `.0` is the stamp of
    /// the shared borrow whose frozen zone the walk left at the handle, or that was taken of the
    /// handle's storage, if any: an `&mut` the handle's storage holds, made outside it, is a
    /// loan of storage that is no handle's, which that borrow freezes again (R-Loan clause 21;
    /// decisions 6583, 6701).
    Handle(Option<u64>),
    /// Past an instance's root, in its state's own storage (its fields, what its boxes hold),
    /// which is as a handle's except under a fresh shared borrow of an exclusive instance's
    /// state (`Fresh::Own`); `.0` as for `Handle`.
    State(Option<u64>),
}

impl Freeze {
    /// The stamp of the shared borrow whose frozen zone the walk is in or left at a handle.
    fn carried(self) -> Option<u64> {
        match self {
            Freeze::Open => None,
            Freeze::Frozen(t) => Some(t),
            Freeze::Handle(c) | Freeze::State(c) => c,
        }
    }
}

/// Whether a borrow made of or through handler state is fresh: no clause of its instances
/// entered since it was taken (`M::through`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Fresh {
    /// One was, or it names no instance (`Insts::NONE`): nothing past it is frozen.
    No,
    /// None was, and a `finally` made it of or through a `shared` instance's state
    /// (`Access::fin`): as one made outside the state, except over the state's own storage,
    /// which a clause of that instance entered before it was taken may write (R-Loan clause 4).
    Yes,
    /// None was, and each instance is exclusive or a clause made it: as one made outside the
    /// state, the state's own storage included (R-Loan clauses 14 and 15 hold in the activation
    /// that took it; a `shared` instance's clauses borrow no `mut` field, R-SharedState clause 8).
    Own,
}

impl Zone {
    /// Behind no shared borrow, past no handle.
    pub(super) const OPEN: Zone = Zone {
        freeze: Freeze::Open,
        state: None,
    };

    /// The zone past a reference with access `a`; `fresh`: made of or through handler state,
    /// and no clause of its instances entered since (`M::through`), so it is as one made
    /// outside the state, else nothing past it is frozen. A shared borrow starts its own zone,
    /// which past a handle carries its stamp; an `&mut` made past a handle keeps what the walk
    /// carried; an `&mut` made outside one leads out of a handle's storage, back into the
    /// frozen zone carried there or into the open.
    pub(super) fn through(self, a: Access, fresh: Fresh) -> Zone {
        let (past, state) = match a.past {
            Past::State(lies) => {
                let state = Some(merge(self.state, a.inst));
                let past = match (fresh, lies) {
                    (Fresh::No, _) => {
                        let freeze = if lies == Lies::Open {
                            Freeze::Open
                        } else {
                            Freeze::Handle(None)
                        };
                        return Zone { freeze, state };
                    }
                    (_, Lies::Open) => Past::No,
                    (Fresh::Own, Lies::Own) => Past::No,
                    _ => Past::Handle,
                };
                (past, state)
            }
            p if a.write => (p, self.state),
            p => (p, None),
        };
        let freeze = match (a.write, past) {
            (false, Past::No) => Freeze::Frozen(a.epoch),
            (false, _) => Freeze::Handle(Some(a.epoch)),
            (true, Past::No) => match self.freeze {
                Freeze::Handle(Some(t)) | Freeze::State(Some(t)) => Freeze::Frozen(t),
                Freeze::Handle(None) | Freeze::State(None) => Freeze::Open,
                f => f,
            },
            (true, _) => Freeze::Handle(self.freeze.carried()),
        };
        Zone { freeze, state }
    }

    /// Where a borrow made from a raw pointer lies (`Value::Ptr::past`): past a handle if the
    /// pointer was read past one, else in no frozen zone, a borrow made now.
    pub(super) fn past(past: bool) -> Zone {
        let freeze = if past {
            Freeze::Handle(None)
        } else {
            Freeze::Open
        };
        Zone {
            freeze,
            state: None,
        }
    }

    /// Whether the walk is past a handle or handler state, where a borrow made takes
    /// `Past::Handle` or `Past::State` and a pointer read is marked `Value::Ptr::past`.
    pub(super) fn is_past(self) -> bool {
        self.state.is_some() || matches!(self.freeze, Freeze::Handle(_) | Freeze::State(_))
    }

    /// The zone past a handle entered from `self`, into the state of instance `inst` if given:
    /// what the walk carried. Inside what a fresh shared borrow of an exclusive instance's
    /// state freezes (`Fresh::Own`), the instance's own storage stays frozen.
    pub(super) fn past_handle(self, inst: Option<u32>) -> Zone {
        let Some(j) = inst else {
            return Zone {
                freeze: Freeze::Handle(self.freeze.carried()),
                state: self.state,
            };
        };
        let freeze = match self.freeze {
            Freeze::Frozen(t) => Freeze::Frozen(t),
            f => Freeze::State(f.carried()),
        };
        Zone {
            freeze,
            state: Some(merge(self.state, Insts::one(j))),
        }
    }
}

/// The state instances of a walk that passed `state` and then the instances `b` names.
fn merge(state: Option<Insts>, b: Insts) -> Insts {
    state.map_or(b, |s| s.and(b))
}

/// The value of an `Atomic` cell.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AtomicVal {
    Int(i64),
    Fixed(IntTy, i128),
    Bool(bool),
    /// A raw pointer `(allocation, slot, mark bits)`: loading or storing it accesses nothing
    /// (decision 2000), and `compare_exchange` compares all three, provenance included.
    Ptr(Id, usize, usize),
}

/// What an `Atomic` cell holds: its operands are converted to it.
#[derive(Clone, Copy)]
pub(super) enum AtomicElem {
    Int,
    Fixed(IntTy),
    Bool,
    Ptr,
}

impl AtomicVal {
    pub(super) fn elem(self) -> AtomicElem {
        match self {
            AtomicVal::Int(_) => AtomicElem::Int,
            AtomicVal::Fixed(it, _) => AtomicElem::Fixed(it),
            AtomicVal::Bool(_) => AtomicElem::Bool,
            AtomicVal::Ptr(..) => AtomicElem::Ptr,
        }
    }
}

impl AtomicElem {
    /// The cell's type, the `T` of `Atomic[T]`, as `compare_exchange`'s `Result` is
    /// instantiated at run time. A pointer's region and pointee are not kept at run time; a
    /// `Ptr` of any of them has one layout, which is all a `Result` object's type is read for.
    pub(super) fn ty(self) -> Ty {
        match self {
            AtomicElem::Int => Ty::Int,
            AtomicElem::Fixed(it) => Ty::Fixed(it),
            AtomicElem::Bool => Ty::Bool,
            AtomicElem::Ptr => Ty::Ptr(crate::prelude::HEAP.into(), Box::new(Ty::Unit)),
        }
    }
}

/// A `Mutex[T]`: its contents live in `cell`; `clock` is what its last unlock released;
/// `holder` is the simulated thread that took the lock, while it is held.
#[derive(Clone)]
pub(super) struct MutexCell {
    pub(super) cell: Id,
    pub(super) holder: Option<Thread>,
    pub(super) destroyed: bool,
    clock: Clock,
}

impl crate::por::Owns for MutexCell {
    fn owned(&self) -> usize {
        crate::por::heap(&self.clock)
    }
}

impl MutexCell {
    pub(super) fn new(cell: Id) -> Self {
        MutexCell {
            cell,
            holder: None,
            destroyed: false,
            clock: Vec::new(),
        }
    }

    /// Taken by thread `t`: what its last unlock released, which the taker acquires.
    pub(super) fn lock(&mut self, t: Thread) -> &Clock {
        self.holder = Some(t);
        &self.clock
    }

    /// Given up: the clock its unlock releases into.
    pub(super) fn unlock(&mut self) -> &mut Clock {
        self.holder = None;
        &mut self.clock
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An object's slot is reusable once its contents are freed only when the object is inline:
    /// an array, struct or variant, no box, in no region and on no storage of its own
    /// (`M::free_contents`). A box whose storage `reclaim` took back, or a pool node's object,
    /// keeps its slot; the suites the mutation pass runs did not tell these apart (decision 10401).
    #[test]
    fn only_an_inline_object_is_reusable() {
        let array = || {
            Obj::new(
                ObjKind::Array(8, 8, Store::Fields),
                Vec::new(),
                Vec::new(),
                None,
                0,
                0,
            )
        };
        let st = Lease {
            block: 1,
            off: 0,
            size: 8,
            align: 8,
        };
        assert!(array().reusable());
        let cell = Obj::new(ObjKind::Cell, Vec::new(), Vec::new(), None, 0, 0);
        assert!(!cell.reusable());
        let mut boxed = array();
        boxed.boxed_on(st);
        assert!(!boxed.reusable());
        assert!(boxed.take_storage().is_some() && !boxed.reusable());
        let mut placed = array();
        placed.region = Some(2);
        assert!(!placed.reusable());
        let mut stored = array();
        stored.on_storage(st);
        assert!(!stored.reusable());
    }
}
