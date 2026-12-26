//! The `noalias` monitor (core.md §8.24): what native code assumes of a parameter it marks
//! `noalias` or `noalias readonly` (`check::Index::param_alias`, LLVM LangRef "Function
//! Parameter Attributes", in J. Hostert's operational reading, 2025). For each activation of a
//! function, or of a clause holding no continuation, whose parameter it marks, a location the
//! parameter's referent holds in place that is accessed during the activation both through a
//! reference based on the parameter and through one that is not, and written by either, is a
//! hit.
//!
//! Provenance: a reference's place carries its tag (`Place::via`); a walk sets the machine's
//! `M::via` to the tag of the place it ended in, and an access (`M::access`) tells the monitor
//! it. A parameter marked `noalias` is given a fresh tag at entry, a child of its argument's; a
//! copy or a reborrow keeps the tag of what it was taken through, so "based on" is "a
//! descendant of". A pointer `slice_ptr` takes from a view keeps the view's tag
//! (`Value::Ptr::via`), and a borrow made from it, or an access straight through it
//! (`ptr_read`, `ptr_write`, `ptr_copy`, `ptr_move`), takes the pointer's; any other pointer has
//! none (`UNKNOWN`), and a write through one is the root's (`raw_put`). Accesses with no tracked
//! provenance count for no route (§8.24 WP1).
//! A route through a raw-pointer built-in the user's own file calls carries the `UNSAFE` bit
//! beside its tag, which every copy, walk and activation based on it keeps: a hit is that
//! `unsafe` code's obligation when the parameter's argument carried it, or when the other
//! route's accesses that carried it alone conflict with the parameter's (§8.24 *Reporting*).
//! Nothing is recorded while no activation with a marked parameter is live.
//!
//! A view's slots are a footprint's range (`Stretch`), not one location each, and what those
//! slots hold in place is kept once for every footprint over the allocation (`Cover`), each
//! slot's share computed again only after a store reaches it: a call handing on a view of `n`
//! slots costs no work per slot, so an interpreted sort over a view is not quadratic.

use std::collections::{HashSet, VecDeque};
use std::hash::BuildHasherDefault;

use super::object::Place;
use super::race::Acc;
use super::*;
use crate::por::{IdHasher, IdMap, Loc};

type IdSet<K> = HashSet<K, BuildHasherDefault<IdHasher>>;

/// The provenance of an access through a raw pointer or a built-in that walks no reference:
/// neither through an activation's tag nor around it.
pub(super) const UNKNOWN: u64 = u64::MAX >> 1;

/// The bit a provenance word carries beside its tag (or beside `UNKNOWN`) when its route went
/// through a raw-pointer built-in the user's own file called, not std's or the prelude's: a
/// borrow `ptr_ref`, `ptr_mut`, `ptr_slice` or `ptr_slice_mut` made, or an access straight
/// through a pointer (`M::own_raw`; a root write through an untagged one keeps none). It
/// changes no route, only whose obligation a hit is.
pub(super) const UNSAFE: u64 = 1 << 63;

/// Whether provenance word `via` names no tracked tag (`UNKNOWN`, with the `UNSAFE` bit or not).
pub(super) fn untracked(via: u64) -> bool {
    via & !UNSAFE == UNKNOWN
}

/// The run's `noalias` monitor.
#[derive(Clone)]
pub(super) struct Na<'p> {
    /// The parent of each tag from `base` on; tag 0 is the root, what no tracked reference
    /// reached. Tags are never reused, and a tag older than every live activation's is never
    /// walked (`based`), so only those from the oldest live activation's are kept.
    parent: VecDeque<u64>,
    base: u64,
    /// The activations running, each with its parameter.
    acts: Vec<Act<'p>>,
    /// How many live activations' footprints name each location and object (`Foot::keys`), so
    /// an access no footprint names costs one lookup.
    index: IdMap<Key, u32>,
    /// Per allocation (`Key::Raw`, or the array `Key::Obj` of an array's view) some live
    /// footprint's stretch lies in, what its slots hold in place.
    covers: IdMap<Key, Cover>,
    /// Per object a covered slot holds in place (the value in it, or inline inside that value),
    /// the slots that hold it: what `Na::holds` asks of a stretch.
    held: IdMap<Id, Vec<(Key, usize)>>,
    /// Covered slots a store reached since their share was computed, computed again before the
    /// next access (`Na::take_dirty`).
    dirty: Vec<(Key, usize)>,
    /// Whether some activation's footprint, or some covered slot's share, is stale.
    stale: bool,
    hit: Option<Hit>,
    /// The tag each byte source's latest operand walk ended in (`span_walk`): a byte built-in
    /// reads and writes its spans after walking all its operands.
    spans: std::cell::RefCell<Vec<(SpanKey, u64)>>,
}

/// A run's first hit, and the span, trace length and stdout length then.
#[derive(Clone)]
struct Hit {
    detail: String,
    /// Whether it is the `unsafe` code's obligation (`Route::by_unsafe`).
    by_unsafe: bool,
    span: Span,
    trace: usize,
    stdout: usize,
}

/// The routes that accessed a location of a live activation's referent, when they conflict
/// (`Na::access`): what the hit names.
#[derive(Clone, Copy)]
pub(super) struct Route<'p> {
    who: &'p str,
    param: &'p str,
    readonly: bool,
    seen: u8,
    /// Whether the conflict is the user's `unsafe` code's (`UNSAFE`): the parameter's argument
    /// carried the bit, or the other route's accesses that carried it conflict on their own
    /// with the parameter's.
    pub(super) by_unsafe: bool,
}

impl Route<'_> {
    /// The hit's text, for the location the machine calls `loc`.
    pub(super) fn detail(&self, loc: &str) -> String {
        let s = self.seen;
        let route = |r, w| match (s & r != 0, s & w != 0) {
            (true, true) => "read and written",
            (false, true) => "written",
            _ => "read",
        };
        let kind = if self.readonly {
            "noalias readonly"
        } else {
            "noalias"
        };
        format!(
            "`{}`'s {kind} parameter `{}`: {} was {} through it and {} through another route during the call",
            self.who,
            self.param,
            loc,
            route(P_READ, P_WRITE),
            route(O_READ, O_WRITE),
        )
    }
}

/// The source a byte built-in's operand names: the raw allocation its view lies in, an array's
/// view allocation (`RawAlloc::elems`) or a `Buf<u8>`'s block.
pub(super) type SpanKey = Id;

/// What a footprint names in `Na::index`: a location, an object whose every field and element it
/// holds (or an array a stretch lies in), or a raw allocation a stretch lies in.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Key {
    Loc(Loc),
    Obj(Id),
    Raw(Id),
}

/// Slots `lo .. hi` of a view's allocation (`Slot::RawSlice`): of raw allocation `a`
/// (`Key::Raw(a)`), whose locations are `Loc::Raw(a, j)`, or of the array `o` an array's view
/// names (`Key::Obj(o)`), whose locations are `Loc::Field(o, j)` (`M::raw_loc`).
#[derive(Clone, Copy)]
struct Stretch {
    key: Key,
    lo: usize,
    hi: usize,
}

impl Stretch {
    /// The slot location `l` is, when it is one of the stretch's.
    fn at(&self, l: Loc) -> Option<usize> {
        let j = match (self.key, l) {
            (Key::Raw(a), Loc::Raw(b, j)) | (Key::Obj(a), Loc::Field(b, j)) if a == b => j,
            _ => return None,
        };
        (self.lo..self.hi).contains(&j).then_some(j)
    }
}

/// What the slots of one allocation hold in place, for the live footprints whose stretches lie
/// in it. Invariant: for each slot in `done`, its share in `slots` (none when it holds no object
/// in place) is what `M::na_held` gives for it now, but for a store since, which `Na::stored`
/// queued in `Na::dirty` and the next access computes again before it asks.
#[derive(Clone, Default)]
struct Cover {
    /// How many live footprints' stretches lie in it.
    feet: u32,
    /// The slots whose shares are computed: disjoint ranges, ascending, never adjacent.
    done: Vec<(usize, usize)>,
    /// Per computed slot holding an object in place, the objects it holds in place.
    slots: IdMap<usize, Vec<Id>>,
}

impl Cover {
    fn is_done(&self, j: usize) -> bool {
        let i = self.done.partition_point(|&(_, hi)| hi <= j);
        self.done.get(i).is_some_and(|&(lo, _)| lo <= j)
    }

    /// Slots `lo .. hi` are computed from now on: the ranges of them that were not.
    fn take(&mut self, lo: usize, hi: usize) -> Vec<(usize, usize)> {
        if hi <= lo {
            return Vec::new();
        }
        let mut gaps = Vec::new();
        let mut at = lo;
        let mut merged = (lo, hi);
        let mut kept = Vec::with_capacity(self.done.len() + 1);
        for &(a, b) in &self.done {
            if b < lo || hi < a {
                kept.push((a, b));
                continue;
            }
            if at < a {
                gaps.push((at, a));
            }
            at = at.max(b);
            merged = (merged.0.min(a), merged.1.max(b));
        }
        if at < hi {
            gaps.push((at, hi));
        }
        let i = kept.partition_point(|&(a, _)| a < merged.0);
        kept.insert(i, merged);
        self.done = kept;
        gaps
    }
}

#[cfg(test)]
thread_local! {
    /// The monitor's work on this thread: the locations, objects and stretches of each footprint
    /// it computed, and the slots whose shares it did with what they hold.
    pub(super) static WORK: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn count(n: usize) {
    WORK.set(WORK.get() + n as u64);
}

/// Takes slot `at` out of object `o`'s holders.
fn unhold(held: &mut IdMap<Id, Vec<(Key, usize)>>, o: Id, at: (Key, usize)) {
    if let Some(v) = held.get_mut(&o) {
        if let Some(p) = v.iter().position(|&x| x == at) {
            v.swap_remove(p);
        }
        if v.is_empty() {
            held.remove(&o);
        }
    }
}

/// Slot `j` of the allocation a cover's `key` names, as `M::slot_val` reads it.
fn slot_of(key: Key, j: usize) -> Slot {
    match key {
        Key::Raw(a) => Slot::Raw(a, j),
        Key::Obj(o) => Slot::Field(o, j),
        Key::Loc(_) => unreachable!("a cover's key names an allocation"),
    }
}

/// A live activation's marked parameter.
#[derive(Clone)]
struct Act<'p> {
    tag: u64,
    /// The referent's place (its `via` the tag).
    place: Place<'p>,
    /// The parameter's cell, whose end ends the activation. A `noalias readonly` parameter is
    /// checked as a `noalias` one: no write goes through it.
    cell: Id,
    /// What the hit names: the function or clause, its parameter and how it is marked.
    who: &'p str,
    param: &'p str,
    readonly: bool,
    /// Whether the argument's word carried `UNSAFE`: an `&mut` the user's `unsafe` code made,
    /// whose uniqueness is that code's obligation (design decision 65).
    by_unsafe: bool,
    foot: Foot,
    /// Whether a write may have changed `foot` since it was computed.
    stale: bool,
    /// Per location, the routes that accessed it (`P_*`, `O_*`).
    seen: IdMap<Loc, u8>,
}

const P_READ: u8 = 1;
const P_WRITE: u8 = 2;
const O_READ: u8 = 4;
const O_WRITE: u8 = 8;
/// The other route's accesses that carried `UNSAFE`, beside `O_READ` and `O_WRITE`.
const U_READ: u8 = 16;
const U_WRITE: u8 = 32;

/// Whether the routes `seen` names conflict: the parameter's and those of `o_read` and `o_write`
/// (another route's, or the part of it that carried `UNSAFE`), one of them a write.
fn conflict(seen: u8, o_read: u8, o_write: u8) -> bool {
    seen & (P_READ | P_WRITE) != 0
        && seen & (o_read | o_write) != 0
        && seen & (P_WRITE | o_write) != 0
}

/// The locations a referent holds in place: its slot's, every field and byte of the objects it
/// holds in place, a byte range, or a view's slots (`stretch`) with every field and byte of the
/// objects they hold in place (`Na::held`); and the slots its place's walk passes on the way
/// (`path`), whose write may move it.
#[derive(Clone, Default)]
pub(super) struct Foot {
    locs: IdSet<Loc>,
    objs: IdSet<Id>,
    stretch: Option<Stretch>,
    path: Vec<Loc>,
}

impl Foot {
    /// Whether it holds location `loc`, but for a field or element of an object its stretch's
    /// slots hold in place (`Na::holds`).
    fn holds(&self, loc: Loc) -> bool {
        match loc {
            Loc::Field(o, _) if self.objs.contains(&o) => true,
            l => self.locs.contains(&l) || self.stretch.is_some_and(|s| s.at(l).is_some()),
        }
    }

    /// Whether its stretch's slots hold object `o` in place now, by `held`, the covered slots
    /// holding each object (`Na::held`).
    fn stretch_holds(&self, o: Id, held: &IdMap<Id, Vec<(Key, usize)>>) -> bool {
        self.stretch.is_some_and(|s| {
            (held.get(&o)).is_some_and(|at| {
                (at.iter()).any(|&(k, j)| k == s.key && (s.lo..s.hi).contains(&j))
            })
        })
    }

    /// Its place's walk passes slot `l` on the way.
    pub(super) fn pass(&mut self, l: Loc) {
        self.path.push(l);
    }

    /// Whether its place's walk passes slot `l` on the way, so that a store to `l` may move
    /// what it reaches.
    fn passes(&self, l: Loc) -> bool {
        self.path.contains(&l)
    }

    /// What a copy of it allocates (`Na::bytes`): a location's slot, with its control byte, for
    /// each location it holds and each slot on its way, and 8 bytes an object.
    fn bytes(&self) -> usize {
        let seen = std::mem::size_of::<(Loc, u8)>();
        seen * (self.locs.len() + self.path.len()) + 8 * self.objs.len()
    }

    /// It holds location `l`.
    pub(super) fn hold(&mut self, l: Loc) {
        self.locs.insert(l);
    }

    /// It holds object `o`'s every field and element; whether `o` is new to it.
    pub(super) fn hold_obj(&mut self, o: Id) -> bool {
        self.objs.insert(o)
    }

    /// It holds slots `k .. k + n` of raw allocation `a`, the view of array `elems` if it names
    /// one, and what they hold in place.
    pub(super) fn hold_stretch(&mut self, a: Id, elems: Option<Id>, k: usize, n: usize) {
        let key = elems.map_or(Key::Raw(a), Key::Obj);
        self.stretch = Some(Stretch {
            key,
            lo: k,
            hi: k + n,
        });
    }

    /// The objects it holds in place.
    pub(super) fn into_objs(self) -> Vec<Id> {
        self.objs.into_iter().collect()
    }

    fn keys(&self) -> impl Iterator<Item = Key> + '_ {
        let locs = self.locs.iter().chain(&self.path).map(|&l| Key::Loc(l));
        let objs = self.objs.iter().copied();
        let stretch = self.stretch.map(|s| s.key);
        locs.chain(objs.map(Key::Obj)).chain(stretch)
    }
}

/// Takes footprint `f`'s keys out of `index`.
fn unindex(index: &mut IdMap<Key, u32>, f: &Foot) {
    for k in f.keys() {
        if let Some(n) = index.get_mut(&k) {
            *n -= 1;
            if *n == 0 {
                index.remove(&k);
            }
        }
    }
}

impl Na<'_> {
    pub(super) fn new() -> Self {
        Na {
            parent: VecDeque::new(),
            base: 1,
            acts: Vec::new(),
            index: IdMap::default(),
            covers: IdMap::default(),
            held: IdMap::default(),
            dirty: Vec::new(),
            stale: false,
            hit: None,
            spans: Default::default(),
        }
    }

    /// Whether an access may concern an activation: one with a marked parameter is live.
    pub(super) fn watching(&self) -> bool {
        !self.acts.is_empty()
    }

    fn fresh(&mut self, parent: u64) -> u64 {
        let t = self.base + self.parent.len() as u64;
        let parent = parent & !UNSAFE;
        self.parent
            .push_back(if parent == UNKNOWN { 0 } else { parent });
        t
    }

    /// The bytes the monitor holds, for `M::bytes`.
    pub(super) fn bytes(&self) -> usize {
        use std::mem::size_of;
        let seen = size_of::<(Loc, u8)>();
        let slot = size_of::<(Key, usize)>();
        let covers = (self.covers.values())
            .map(|c| {
                size_of::<(Key, Cover)>()
                    + size_of::<(usize, usize)>() * c.done.len()
                    + (c.slots.values())
                        .map(|v| size_of::<(usize, Vec<Id>)>() + 8 * v.len())
                        .sum::<usize>()
            })
            .sum::<usize>();
        let held = (self.held.values())
            .map(|v| size_of::<(Id, Vec<(Key, usize)>)>() + slot * v.len())
            .sum::<usize>();
        8 * self.parent.len()
            + covers
            + held
            + slot * self.dirty.len()
            + (self.acts.iter())
                .map(|a| size_of::<Act<'_>>() + seen * a.seen.len() + a.foot.bytes())
                .sum::<usize>()
    }

    /// Whether footprint `f` holds location `loc`: what a footprint of a location per slot
    /// held, its stretch's slots and what they hold in place now (`held`) included.
    fn holds(&self, f: &Foot, loc: Loc) -> bool {
        let o = match loc {
            _ if f.holds(loc) => return true,
            Loc::Field(o, _) => o,
            _ => return false,
        };
        f.stretch_holds(o, &self.held)
    }

    /// Whether some live footprint may hold `loc`, by `index` and `held`: one lookup or two
    /// when none does.
    fn named(&self, loc: Loc) -> bool {
        let key = |k| self.index.contains_key(&k);
        let whole = match loc {
            Loc::Field(o, _) => key(Key::Obj(o)) || self.held.contains_key(&o),
            Loc::Raw(a, _) => key(Key::Raw(a)),
            _ => false,
        };
        whole || key(Key::Loc(loc))
    }

    /// Takes footprint `f` out of `index` and its stretch out of its cover, which ends with its
    /// last stretch.
    fn unfoot(&mut self, f: &Foot) {
        unindex(&mut self.index, f);
        let Some(s) = f.stretch else { return };
        let Some(c) = self.covers.get_mut(&s.key) else {
            return;
        };
        c.feet -= 1;
        if c.feet == 0
            && let Some(c) = self.covers.remove(&s.key)
        {
            for (j, objs) in c.slots {
                for o in objs {
                    unhold(&mut self.held, o, (s.key, j));
                }
            }
        }
    }

    /// The covered slot location `loc` is, if one is computed.
    fn covered(&self, loc: Loc) -> Option<(Key, usize)> {
        let (key, j) = match loc {
            Loc::Raw(a, j) => (Key::Raw(a), j),
            Loc::Field(o, j) => (Key::Obj(o), j),
            _ => return None,
        };
        (self.covers.get(&key)).and_then(|c| c.is_done(j).then_some((key, j)))
    }
}

/// The events the run tells the monitor.
impl<'p> Na<'p> {
    /// An activation begins whose parameter, held in cell `cell`, borrows `place` and native
    /// code marks it `noalias` (`readonly`: `noalias readonly`): `place` with a fresh tag, a
    /// child of its own, which the cell's reference takes, keeping its `UNSAFE` bit.
    pub(super) fn enter(
        &mut self,
        mut place: Place<'p>,
        cell: Id,
        who: &'p str,
        param: &'p str,
        readonly: bool,
    ) -> Place<'p> {
        let tag = self.fresh(place.via);
        let by_unsafe = place.via & UNSAFE != 0;
        place.via = tag | (place.via & UNSAFE);
        let tagged = place.clone();
        self.acts.push(Act {
            tag,
            place,
            cell,
            who,
            param,
            readonly,
            by_unsafe,
            foot: Foot::default(),
            stale: true,
            seen: IdMap::default(),
        });
        self.stale = true;
        tagged
    }

    /// Cell `c` ends, and with it the activation whose parameter it holds; the tags older than
    /// every activation still live are dropped.
    pub(super) fn end_cell(&mut self, c: Id) {
        while let Some(i) = self.acts.iter().position(|r| r.cell == c) {
            let act = self.acts.remove(i);
            self.unfoot(&act.foot);
        }
        let oldest =
            (self.acts.iter().map(|r| r.tag).min()).unwrap_or(self.base + self.parent.len() as u64);
        let drop = (oldest - self.base) as usize;
        self.parent.drain(..drop);
        self.base = oldest;
    }

    /// Whether some activation's footprint, or some covered slot's share, must be computed
    /// again before the next access.
    pub(super) fn stale(&self) -> bool {
        self.stale
    }

    /// How many activations are live.
    pub(super) fn live(&self) -> usize {
        self.acts.len()
    }

    /// The referent's place of live activation `i`, when its footprint is stale.
    pub(super) fn stale_place(&self, i: usize) -> Option<&Place<'p>> {
        let act = &self.acts[i];
        act.stale.then_some(&act.place)
    }

    /// Live activation `i`'s footprint is `foot` now. A stretch in it is computed by
    /// `missing(i)` and `fill` before the next access.
    pub(super) fn set_foot(&mut self, i: usize, foot: Foot) {
        #[cfg(test)]
        count(1 + foot.keys().count());
        for k in foot.keys() {
            *self.index.entry(k).or_insert(0) += 1;
        }
        if let Some(s) = foot.stretch {
            self.covers.entry(s.key).or_default().feet += 1;
        }
        let old = std::mem::replace(&mut self.acts[i].foot, foot);
        self.unfoot(&old);
        self.acts[i].stale = false;
    }

    /// The slots of live activation `i`'s stretch whose shares no footprint has computed yet,
    /// which `fill` gives now; they count as computed from here. None where the slots of the
    /// allocation one names hold no object (`objects`): each share is empty, as a view of
    /// scalars' is, and a call handing one on costs nothing per slot.
    pub(super) fn missing(&mut self, i: usize, objects: impl Fn(Slot) -> bool) -> Vec<Slot> {
        let Some(s) = self.acts[i].foot.stretch else {
            return Vec::new();
        };
        let Some(c) = self.covers.get_mut(&s.key) else {
            return Vec::new();
        };
        let gaps = c.take(s.lo, s.hi);
        if !objects(slot_of(s.key, s.lo)) {
            return Vec::new();
        }
        (gaps.into_iter())
            .flat_map(|(lo, hi)| lo..hi)
            .map(|j| slot_of(s.key, j))
            .collect()
    }

    /// The covered slots a store reached since their shares were computed, to `fill` again.
    pub(super) fn take_dirty(&mut self) -> Vec<Slot> {
        let dirty = std::mem::take(&mut self.dirty);
        (dirty.into_iter()).map(|(k, j)| slot_of(k, j)).collect()
    }

    /// Covered slot `s` holds `objs` in place now (`M::na_held`): its share, unless no stretch
    /// covers it any more.
    pub(super) fn fill(&mut self, s: Slot, objs: Vec<Id>) {
        #[cfg(test)]
        count(1 + objs.len());
        let at = match s {
            Slot::Raw(a, j) => (Key::Raw(a), j),
            Slot::Field(o, j) => (Key::Obj(o), j),
            _ => return,
        };
        let Some(c) = self.covers.get_mut(&at.0) else {
            return;
        };
        if !c.is_done(at.1) {
            return;
        }
        if let Some(old) = c.slots.remove(&at.1) {
            for o in old {
                unhold(&mut self.held, o, at);
            }
        }
        if objs.is_empty() {
            return;
        }
        for &o in &objs {
            self.held.entry(o).or_default().push(at);
        }
        c.slots.insert(at.1, objs);
    }

    /// Every stale footprint has been computed again (`set_foot`).
    pub(super) fn refreshed(&mut self) {
        self.stale = false;
    }

    /// An access `acc` of `loc`, through the reference provenance word `via` names: the routes
    /// that conflict on it, the first time a live activation's do while the run has no hit yet.
    pub(super) fn access(&mut self, loc: Loc, acc: Acc, via: u64) -> Option<Route<'p>> {
        if !self.named(loc) {
            return None;
        }
        // An access with no tracked provenance (a read through an untagged pointer) counts
        // for no route.
        if untracked(via) {
            return None;
        }
        let by_unsafe = via & UNSAFE != 0;
        let mut found = None;
        // The activations in descending tag order beside `via`'s ancestors, walked down once:
        // every tag's parent is older, and no activation's tag is below `base`.
        let mut up = via & !UNSAFE;
        for i in (0..self.acts.len()).rev() {
            let act = &self.acts[i];
            if !self.holds(&act.foot, loc) {
                continue;
            }
            while up > act.tag {
                up = self.parent[(up - self.base) as usize];
            }
            let act = &mut self.acts[i];
            let bit = match (up == act.tag, acc, by_unsafe) {
                (true, Acc::Read, _) => P_READ,
                (true, Acc::Write, _) => P_WRITE,
                (false, Acc::Read, false) => O_READ,
                (false, Acc::Write, false) => O_WRITE,
                (false, Acc::Read, true) => O_READ | U_READ,
                (false, Acc::Write, true) => O_WRITE | U_WRITE,
            };
            let s = act.seen.entry(loc).or_insert(0);
            *s |= bit;
            let s = *s;
            if found.is_none() && conflict(s, O_READ, O_WRITE) {
                found = Some((i, s));
            }
        }
        let (i, seen) = found.filter(|_| self.hit.is_none())?;
        let act = &self.acts[i];
        Some(Route {
            who: act.who,
            param: act.param,
            readonly: act.readonly,
            seen,
            by_unsafe: act.by_unsafe || conflict(seen, U_READ, U_WRITE),
        })
    }

    /// The run's first hit: `detail`, the `unsafe` code's when `by_unsafe`, at `span`, with
    /// `trace` steps and `stdout` bytes then.
    pub(super) fn hit(
        &mut self,
        detail: String,
        by_unsafe: bool,
        span: Span,
        trace: usize,
        stdout: usize,
    ) {
        self.hit = Some(Hit {
            detail,
            by_unsafe,
            span,
            trace,
            stdout,
        });
    }

    /// Ends the run at its first hit, if it had one: takes the run's span, trace and stdout
    /// back to where they were then, and gives the hit's text and whether it is the `unsafe`
    /// code's obligation.
    pub(super) fn rewind<T>(
        &mut self,
        span: &mut Span,
        trace: &mut Vec<T>,
        stdout: &mut Vec<u8>,
    ) -> Option<(String, bool)> {
        let hit = self.hit.take()?;
        *span = hit.span;
        trace.truncate(hit.trace);
        stdout.truncate(hit.stdout);
        Some((hit.detail, hit.by_unsafe))
    }

    /// Location `loc` was just stored to over a value that held an object or nothing. In a
    /// footprint or on the way to its referent, the store may have changed what the referent
    /// holds in place: that activation's footprint is computed again at the next access, and so
    /// is the share of a covered slot it is or whose object it is a field of.
    pub(super) fn stored(&mut self, loc: Loc) {
        if !self.named(loc) {
            return;
        }
        if let Some(at) = self.covered(loc) {
            self.dirty.push(at);
            self.stale = true;
        }
        if let Loc::Field(o, _) = loc
            && let Some(at) = self.held.get(&o)
        {
            self.dirty.extend_from_slice(at);
            self.stale = true;
        }
        for i in 0..self.acts.len() {
            let foot = &self.acts[i].foot;
            if self.holds(foot, loc) || foot.passes(loc) {
                self.acts[i].stale = true;
                self.stale = true;
            }
        }
    }

    /// A byte built-in's operand walk ended at source `key`, through tag `via`.
    pub(super) fn span_via(&self, key: SpanKey, via: u64) {
        let mut spans = self.spans.borrow_mut();
        spans.retain(|(k, _)| *k != key);
        spans.push((key, via));
        if spans.len() > 8 {
            spans.remove(0);
        }
    }

    /// A byte built-in accesses source `key`: the tag its operand's walk ended in, if known.
    pub(super) fn span_use(&self, key: SpanKey) -> Option<u64> {
        (self.spans.borrow().iter())
            .find(|(k, _)| *k == key)
            .map(|&(_, v)| v)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A footprint's share of a checkpoint's estimate (`Foot::bytes`, `M::bytes`): a slot and
    /// its control byte for each location it holds and each slot on its way, 8 bytes an object.
    /// tests/copies.rs bands whole copies, in which a footprint is too small a part to tell its
    /// terms apart.
    #[test]
    fn a_footprint_counts_its_locations_its_way_and_its_objects() {
        let mut f = Foot::default();
        for i in 0..3 {
            f.hold(Loc::Cell(i));
        }
        f.pass(Loc::Field(7, 0));
        f.pass(Loc::Field(7, 1));
        assert!(f.hold_obj(9) && f.hold_obj(10));
        let seen = std::mem::size_of::<(Loc, u8)>();
        assert_eq!(f.bytes(), 5 * seen + 16);
        assert!(f.passes(Loc::Field(7, 1)) && !f.passes(Loc::Cell(0)));
    }

    /// A cover computes each slot once (`Cover::take`): a range gives back the parts no
    /// earlier range computed, and the computed ranges merge, adjacent ones included.
    #[test]
    fn a_cover_computes_each_slot_once() {
        let mut c = Cover::default();
        assert_eq!(c.take(4, 8), vec![(4, 8)]);
        assert_eq!(c.take(5, 7), vec![]);
        assert_eq!(c.take(10, 12), vec![(10, 12)]);
        assert_eq!(c.take(3, 13), vec![(3, 4), (8, 10), (12, 13)]);
        assert_eq!(c.done, vec![(3, 13)]);
        assert_eq!(c.take(13, 15), vec![(13, 15)]);
        assert_eq!(c.take(0, 2), vec![(0, 2)]);
        assert_eq!(c.take(6, 6), vec![]);
        assert_eq!(c.done, vec![(0, 2), (3, 15)]);
        assert!(c.is_done(0) && c.is_done(1) && !c.is_done(2) && c.is_done(3));
        assert!(c.is_done(14) && !c.is_done(15));
    }

    /// A stretch holds the locations of its slots in its allocation only: a raw allocation's
    /// `Loc::Raw`, an array view's elements `Loc::Field` of the array.
    #[test]
    fn a_stretch_holds_its_slots_locations() {
        let raw = Stretch {
            key: Key::Raw(3),
            lo: 2,
            hi: 5,
        };
        assert_eq!(raw.at(Loc::Raw(3, 2)), Some(2));
        assert_eq!(raw.at(Loc::Raw(3, 4)), Some(4));
        assert_eq!(raw.at(Loc::Raw(3, 5)), None);
        assert_eq!(raw.at(Loc::Raw(3, 1)), None);
        assert_eq!(raw.at(Loc::Raw(4, 3)), None);
        assert_eq!(raw.at(Loc::Field(3, 3)), None);
        let arr = Stretch {
            key: Key::Obj(3),
            ..raw
        };
        assert_eq!(arr.at(Loc::Field(3, 3)), Some(3));
        assert_eq!(arr.at(Loc::Raw(3, 3)), None);
    }
}
