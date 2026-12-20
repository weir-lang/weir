//! Weak-memory value exploration (systems.md §4.5, core.md §4 *Weak memory*): an `Atomic` cell
//! keeps its latest stores in modification order, each with what an acquiring load of it
//! acquires and, by strand, the strand's time when it first knew the store [from loom's
//! `first_seen`]. A strand knows a store once its clock reaches one of those times, so what a
//! strand knows travels along every happens-before edge the data-race monitor makes, and a load
//! may read any store no older than the latest one its strand knows (C++20 [intro.races]
//! coherence; the view-based model of Kang et al., POPL 2017, without promises).

use super::object::AtomicVal;
use super::race::Clock;
use crate::por::{Owns, heap};

/// The stores a cell keeps while the data-race monitor records: a load reads at most
/// `HISTORY - 1` stores back from the latest. Before the first fork one strand runs, which
/// knows the latest store, so a cell keeps one.
pub(super) const HISTORY: usize = 4;

/// One store of a cell.
#[derive(Clone)]
pub(super) struct Store {
    pub(super) val: AtomicVal,
    /// What a load that acquires reading it acquires: the storing strand's clock for a store
    /// that releases, what its last release fence knew for one that does not, joined for an RMW
    /// with what the store it read carried (its release sequence, C++20 [intro.races]).
    pub(super) sync: Clock,
    /// By strand, its own time when it first knew the store: when it wrote or read it, or
    /// learned it at a `SeqCst` fence. One entry a strand, the earliest.
    seen: Vec<(usize, u64)>,
    /// Its number among the cell's stores, in the order they were made.
    stamp: u64,
    /// An RMW: no store goes between it and the store it read (C++20 [atomics.order] p10).
    rmw: bool,
}

impl Store {
    /// A store of `val` by `me`, carrying `sync`; `rmw` for an RMW's. Its cell numbers it.
    pub(super) fn new(val: AtomicVal, sync: Clock, me: Epoch, rmw: bool) -> Self {
        Store {
            val,
            sync,
            seen: vec![me],
            stamp: 0,
            rmw,
        }
    }
}

/// An `Atomic` cell: its latest stores, oldest first in modification order, and its part of
/// the `SeqCst` view.
#[derive(Clone)]
pub(super) struct AtomicCell {
    stores: Vec<Store>,
    /// The stamp of the store a `SeqCst` load reads no earlier than: the latest `SeqCst`
    /// store or RMW, or the latest store a `SeqCst` fence's strand knew, whichever came last.
    sc: Option<u64>,
    /// Stores made so far: the next one's stamp.
    made: u64,
}

/// Where a strand is: its strand and its own time, the epoch of what it does now.
pub(super) type Epoch = (usize, u64);

impl AtomicCell {
    /// A new cell holding `val`, made by `me`, which knows its first store.
    pub(super) fn new(val: AtomicVal, me: Epoch) -> Self {
        AtomicCell {
            stores: vec![Store::new(val, Clock::new(), me, false)],
            sc: None,
            made: 1,
        }
    }

    /// The latest store: what an RMW that goes last reads, an owned cell holds and a strand
    /// that knows every store reads.
    pub(super) fn latest(&self) -> &Store {
        self.stores.last().expect("a cell keeps its latest store")
    }

    pub(super) fn get(&self, i: usize) -> &Store {
        &self.stores[i]
    }

    pub(super) fn len(&self) -> usize {
        self.stores.len()
    }

    fn sc_index(&self) -> Option<usize> {
        let s = self.sc?;
        self.stores.iter().position(|st| st.stamp == s)
    }

    /// The oldest store a strand whose knowledge `knows` tells may read (or write after):
    /// the latest it knows, at the cell's `SeqCst` store or later for a `SeqCst` load (`sc`).
    /// A store older than every one kept is the oldest kept.
    pub(super) fn floor(&self, knows: impl Fn(usize, u64) -> bool, sc: bool) -> usize {
        let known = (self
            .stores
            .iter()
            .rposition(|st| st.seen.iter().any(|&(s, t)| knows(s, t))))
        .unwrap_or(0);
        match self.sc_index() {
            Some(i) if sc => known.max(i),
            _ => known,
        }
    }

    /// `me` knows store `i` from now on.
    pub(super) fn see(&mut self, i: usize, me: Epoch) {
        let seen = &mut self.stores[i].seen;
        if !seen.iter().any(|&(s, _)| s == me.0) {
            seen.push(me);
        }
    }

    /// The older stores than the latest from `floor` on that a load reading one of them could
    /// tell apart from reading the latest or a later one of them, latest first, and how many:
    /// each holds another value, or carries a clock that leaves the reading strand knowing
    /// otherwise (`alike`, which says whether acquiring two clocks leaves it alike). Only when
    /// no later choice can tell what the strand knows of the cell's stores (`M::last_weak`) do
    /// value and clock alone tell two reads apart.
    pub(super) fn told_apart(
        &self,
        floor: usize,
        alike: impl Fn(&Clock, &Clock) -> bool,
    ) -> ([usize; HISTORY], usize) {
        let mut out = [0; HISTORY];
        let mut n = 0;
        let last = self.stores.len() - 1;
        for i in (floor..last).rev() {
            let st = &self.stores[i];
            let same = |j: usize| {
                let o = &self.stores[j];
                o.val == st.val && alike(&o.sync, &st.sync)
            };
            if !same(last) && !out[..n].iter().any(|&j| same(j)) {
                out[n] = i;
                n += 1;
            }
        }
        (out, n)
    }

    /// Keeps of `places` (`earlier_places`, latest first) those where an RMW would read a store
    /// its strand could tell apart from the store each place kept before it reads: another
    /// value, or a clock leaving it knowing otherwise (`alike`, as for `told_apart`).
    pub(super) fn reads_apart(
        &self,
        places: &mut Vec<usize>,
        alike: impl Fn(&Clock, &Clock) -> bool,
    ) {
        let mut kept = 0;
        for i in 0..places.len() {
            let st = &self.stores[places[i] - 1];
            let same = |q: usize| {
                let o = &self.stores[q - 1];
                o.val == st.val && alike(&o.sync, &st.sync)
            };
            if !places[..kept].iter().any(|&q| same(q)) {
                places[kept] = places[i];
                kept += 1;
            }
        }
        places.truncate(kept);
    }

    /// Whether a store of `val` carrying `sync` would be read as the latest store is, by every
    /// strand: the same value and the same clock.
    pub(super) fn latest_alike(&self, val: AtomicVal, sync: &Clock) -> bool {
        let latest = self.latest();
        let (a, b) = (&latest.sync, sync);
        let n = a.len().max(b.len());
        let at = |c: &Clock, k: usize| c.get(k).copied().unwrap_or(0);
        latest.val == val && (0..n).all(|k| at(a, k) == at(b, k))
    }

    /// Where a store may go other than last, latest first: before each later store than
    /// `floor` (its strand's), but never between an RMW and the store it read.
    pub(super) fn earlier_places(&self, floor: usize) -> Vec<usize> {
        (floor + 1..self.stores.len())
            .rev()
            .filter(|&p| !self.stores[p].rmw)
            .collect()
    }

    /// Puts store `st` before store `at` (`len()`: last); `sc` for a `SeqCst` store or RMW,
    /// which becomes the cell's `SeqCst` store. Keeps the `keep` latest.
    pub(super) fn store(&mut self, at: usize, mut st: Store, sc: bool, keep: usize) {
        let stamp = self.made;
        self.made += 1;
        st.stamp = stamp;
        self.stores.insert(at, st);
        if sc {
            self.sc = Some(stamp);
        }
        let gone = self.stores.len().saturating_sub(keep);
        self.stores.drain(..gone);
    }

    /// Stores `val` last when the cell keeps its latest store alone (`HISTORY` no longer
    /// applies: no load reads an older one, so none needs knowing): the store it replaces gives
    /// its clock, which `sync` makes the new store's, emptied first unless it is an RMW's, which
    /// carries on what the store it read carried; `sc` as for `store`.
    pub(super) fn store_only(
        &mut self,
        val: AtomicVal,
        rmw: bool,
        sc: bool,
        sync: impl FnOnce(&mut Clock),
    ) {
        let older = self.stores.len() - 1;
        self.stores.drain(..older);
        let stamp = self.made;
        self.made += 1;
        let st = &mut self.stores[0];
        if !rmw {
            st.sync.clear();
        }
        sync(&mut st.sync);
        st.val = val;
        st.seen.clear();
        st.stamp = stamp;
        st.rmw = rmw;
        if sc {
            self.sc = Some(stamp);
        }
    }

    /// A `SeqCst` fence of `me`, whose knowledge `knows` tells: it learns the cell's `SeqCst`
    /// store, then the latest store it knows becomes the cell's `SeqCst` store, so every later
    /// `SeqCst` fence's strand and `SeqCst` load knows it (the global SC view of the promising
    /// semantics, Kang et al., POPL 2017).
    pub(super) fn sc_fence(&mut self, me: Epoch, knows: impl Fn(usize, u64) -> bool) {
        if let Some(i) = self.sc_index() {
            self.see(i, me);
        }
        let i = self.floor(knows, false);
        self.sc = Some(self.stores[i].stamp);
    }
}

impl Owns for AtomicCell {
    /// Its stores, each store's clock and strands.
    fn owned(&self) -> usize {
        heap(&self.stores)
            + (self.stores.iter())
                .map(|s| heap(&s.sync) + heap(&s.seen))
                .sum::<usize>()
    }
}
