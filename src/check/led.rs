//! Where a value leads when code writes through it, and whether that is all: what `unsafe` code
//! borrowed names no lender, so that no node stands for it, and an empty set of nodes is not yet
//! "nothing" (R-OverflowFact clause 7).

use super::*;

/// The storage a write through some value may land in. Its nodes are read by `named` or `parts`
/// alone, so that each reader says what it makes of the rest.
#[derive(Default)]
pub(super) struct Led {
    to: BTreeSet<usize>,
    /// It may also land where no node says: through an `&mut` with no origins.
    rest: bool,
}

impl Led {
    pub(super) fn new(to: BTreeSet<usize>, rest: bool) -> Led {
        Led { to, rest }
    }

    /// The storage `to`, and no other.
    pub(super) fn only(to: BTreeSet<usize>) -> Led {
        Led { to, rest: false }
    }

    pub(super) fn join(&mut self, o: Led) {
        self.to.extend(o.to);
        self.rest |= o.rest;
    }

    /// Whether it writes nothing at all.
    pub(super) fn is_nothing(&self) -> bool {
        self.to.is_empty() && !self.rest
    }

    /// Its nodes, for a reader that judges what lends storage: lifetimes, loans, shapes and races.
    /// Of storage `unsafe` code borrowed those are that code's obligation (R-UnsafeScope clause
    /// 2), so the rest is no matter there.
    pub(super) fn named(self) -> BTreeSet<usize> {
        self.to
    }

    /// Its nodes, and whether it may land elsewhere too.
    pub(super) fn parts(&self) -> (&BTreeSet<usize>, bool) {
        (&self.to, self.rest)
    }
}
