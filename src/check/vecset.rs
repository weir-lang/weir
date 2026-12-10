//! `VecSet`: a small ordered set as a sorted vector, for an effect's sets of ids and levels.

use std::fmt;

/// An ordered set of a few elements, kept as a sorted vector: an empty one owns no storage,
/// and creating, joining, cloning and dropping one costs a vector's work, not a tree's.
/// Iteration, equality and order are a `BTreeSet`'s.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) struct VecSet<T>(Vec<T>);

impl<T> Default for VecSet<T> {
    fn default() -> Self {
        VecSet(Vec::new())
    }
}

impl<T: fmt::Debug> fmt::Debug for VecSet<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_set().entries(&self.0).finish()
    }
}

impl<T: Ord> VecSet<T> {
    pub(super) fn new() -> Self {
        VecSet(Vec::new())
    }
    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub(super) fn iter(&self) -> std::slice::Iter<'_, T> {
        self.0.iter()
    }
    pub(super) fn first(&self) -> Option<&T> {
        self.0.first()
    }
    pub(super) fn contains(&self, x: &T) -> bool {
        self.0.binary_search(x).is_ok()
    }
    /// Adds `x`; whether it was absent.
    pub(super) fn insert(&mut self, x: T) -> bool {
        match self.0.binary_search(&x) {
            Ok(_) => false,
            Err(i) => {
                self.0.insert(i, x);
                true
            }
        }
    }
    /// Removes `x`; whether it was present.
    pub(super) fn remove(&mut self, x: &T) -> bool {
        match self.0.binary_search(x) {
            Ok(i) => {
                self.0.remove(i);
                true
            }
            Err(_) => false,
        }
    }
    pub(super) fn retain(&mut self, f: impl FnMut(&T) -> bool) {
        self.0.retain(f);
    }
    pub(super) fn clear(&mut self) {
        self.0.clear();
    }
    pub(super) fn is_subset(&self, o: &VecSet<T>) -> bool {
        self.0.iter().all(|x| o.contains(x))
    }
    /// Adds `o`'s elements, keeping this set's storage when `o` adds none.
    // `Eff::join`'s loop body: left to the codegen-unit partition, a split of unrelated files
    // outlined it and `from_iter`/`first_wins`, 0.9% of `weir check`'s instructions (10441).
    #[inline]
    pub(super) fn union(&mut self, o: VecSet<T>) {
        if o.0.is_empty() {
            return;
        }
        if self.0.is_empty() {
            *self = o;
            return;
        }
        if o.is_subset(self) {
            return;
        }
        // A few elements into a large set (a block's effect taking one statement's): those it
        // lacks are found by search (on a tie this set's element stays, as the merge keeps),
        // one goes in where the search found its place, more are appended and the two sorted
        // runs merged in place by the stable sort, which reuses this set's storage: O(N + k)
        // moves whatever `k`, not one shift of the tail per element.
        if o.0.len() * 16 <= self.0.len() {
            let mut add = o.0.into_iter().filter(|x| !self.contains(x));
            let Some(x) = add.next() else { return };
            match add.next() {
                None => {
                    self.insert(x);
                }
                Some(y) => {
                    let rest: Vec<T> = add.collect();
                    self.0.reserve(2 + rest.len());
                    self.0.push(x);
                    self.0.push(y);
                    self.0.extend(rest);
                    self.0.sort();
                }
            }
            return;
        }
        let mine = std::mem::take(&mut self.0);
        let mut out = Vec::with_capacity(mine.len() + o.0.len());
        let (mut a, mut b) = (mine.into_iter().peekable(), o.0.into_iter().peekable());
        loop {
            let next = match (a.peek(), b.peek()) {
                (Some(x), Some(y)) => match x.cmp(y) {
                    std::cmp::Ordering::Less => a.next(),
                    std::cmp::Ordering::Greater => b.next(),
                    std::cmp::Ordering::Equal => {
                        b.next();
                        a.next()
                    }
                },
                (Some(_), None) => a.next(),
                (None, Some(_)) => b.next(),
                (None, None) => break,
            };
            out.extend(next);
        }
        self.0 = out;
    }
}

impl<T: Ord> FromIterator<T> for VecSet<T> {
    #[inline] // as `union`
    fn from_iter<I: IntoIterator<Item = T>>(it: I) -> Self {
        let mut v: Vec<T> = it.into_iter().collect();
        v.sort();
        v.dedup();
        VecSet(v)
    }
}

impl<T: Ord, const N: usize> From<[T; N]> for VecSet<T> {
    fn from(xs: [T; N]) -> Self {
        xs.into_iter().collect()
    }
}

impl<T: Ord> Extend<T> for VecSet<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, it: I) {
        for x in it {
            self.insert(x);
        }
    }
}

impl<T> IntoIterator for VecSet<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<'a, T> IntoIterator for &'a VecSet<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.iter()
    }
}

/// A map of a few entries, kept as a vector sorted by key: `VecSet`'s representation for an
/// effect's per-edge causes and sites. Iteration is a `BTreeMap`'s.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct VecMap<K, V>(Vec<(K, V)>);

impl<K, V> Default for VecMap<K, V> {
    fn default() -> Self {
        VecMap(Vec::new())
    }
}

impl<K: fmt::Debug, V: fmt::Debug> fmt::Debug for VecMap<K, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map()
            .entries(self.0.iter().map(|(k, v)| (k, v)))
            .finish()
    }
}

impl<K: Ord, V> VecMap<K, V> {
    fn find(&self, k: &K) -> Result<usize, usize> {
        self.0.binary_search_by(|(x, _)| x.cmp(k))
    }
    pub(super) fn get(&self, k: &K) -> Option<&V> {
        self.find(k).ok().map(|i| &self.0[i].1)
    }
    pub(super) fn get_mut(&mut self, k: &K) -> Option<&mut V> {
        self.find(k).ok().map(|i| &mut self.0[i].1)
    }
    pub(super) fn contains_key(&self, k: &K) -> bool {
        self.find(k).is_ok()
    }
    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    /// The value at `k`, first set to `v()` if absent.
    pub(super) fn or_insert_with(&mut self, k: K, v: impl FnOnce() -> V) -> &mut V {
        let i = match self.find(&k) {
            Ok(i) => i,
            Err(i) => {
                self.0.insert(i, (k, v()));
                i
            }
        };
        &mut self.0[i].1
    }
    pub(super) fn remove(&mut self, k: &K) -> Option<V> {
        self.find(k).ok().map(|i| self.0.remove(i).1)
    }
    /// Adds `o`'s entries for the keys this map lacks.
    #[inline] // as `VecSet::union`
    pub(super) fn first_wins(&mut self, o: VecMap<K, V>) {
        if self.0.is_empty() {
            *self = o;
            return;
        }
        for (k, v) in o.0 {
            self.or_insert_with(k, || v);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A union of a few elements into a set sixteen times larger takes each one it lacks (the
    /// search path, decision 6322), as the merge does.
    #[test]
    fn a_small_union_into_a_large_set_takes_what_it_lacks() {
        let mut big: VecSet<u32> = (0..64).map(|i| i * 2).collect();
        big.union([3u32, 4].into_iter().collect());
        assert!(big.contains(&3) && big.contains(&4), "{:?}", big.0);
        assert_eq!(big.0.len(), 65);
        big.union([5u32, 7, 6].into_iter().collect());
        assert_eq!(
            big.0,
            ((0..64).map(|i| i * 2).chain([3, 5, 7]))
                .collect::<VecSet<u32>>()
                .0
        );
    }

    /// A few elements united into a set sixteen times their number go in by search, append and
    /// sort: more than two missing ones are appended after the two first (found by the mutation
    /// pass, the reservation `2 + rest.len()`).
    #[test]
    fn a_few_into_many_unite_by_appending() {
        let evens = || (0..200u32).map(|i| 2 * i);
        let mut big: VecSet<u32> = evens().collect();
        big.union(VecSet::from([1, 3, 5, 7, 9]));
        let want: VecSet<u32> = evens().chain([1, 3, 5, 7, 9]).collect();
        assert!(big == want, "{big:?}");
    }
}
