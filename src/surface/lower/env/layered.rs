//! A table of the environment as a program's lowering sees it over std's (`StdBase`): what std's
//! lowering declared, frozen and shared by every program lowered over it, under what this
//! lowering adds, replaces or removes. A frozen table is never written: a write lands in the
//! lowering's own layer, an entry it changes copied there first.

use std::borrow::Borrow;
use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::hash::Hash;
use std::ops::Index;
use std::sync::Arc;

/// A map whose `base` is shared and never written.
#[derive(Clone)]
pub struct Layered<K, V> {
    base: Arc<HashMap<K, V>>,
    /// The entries this lowering added or replaced; `None` removes one of `base`.
    own: HashMap<K, Option<V>>,
    /// How many entries the table holds, the base's and this layer's together.
    len: usize,
}

impl<K, V> Default for Layered<K, V> {
    fn default() -> Self {
        Layered {
            base: Arc::default(),
            own: HashMap::new(),
            len: 0,
        }
    }
}

impl<K: Hash + Eq + Clone, V: Clone> Layered<K, V> {
    pub fn get<Q: Hash + Eq + ?Sized>(&self, k: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        match self.own.get(k) {
            Some(v) => v.as_ref(),
            None => self.base.get(k),
        }
    }

    pub fn contains_key<Q: Hash + Eq + ?Sized>(&self, k: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.get(k).is_some()
    }

    pub fn insert(&mut self, k: K, v: V) {
        let in_base = !self.base.is_empty() && self.base.contains_key(&k);
        match self.own.insert(k, Some(v)) {
            Some(Some(_)) => {}
            Some(None) => self.len += 1,
            None => self.len += usize::from(!in_base),
        }
    }

    /// The entry of `k`, copied into this lowering's layer first when it is the base's.
    pub fn get_mut<Q: Hash + Eq + ?Sized>(&mut self, k: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
    {
        if !self.base.is_empty() && !self.own.contains_key(k) {
            let (key, v) = self.base.get_key_value(k)?;
            self.own.insert(key.clone(), Some(v.clone()));
        }
        self.own.get_mut(k)?.as_mut()
    }

    /// The entry of `k`, `v` inserted when there is none.
    pub fn or_insert(&mut self, k: K, v: V) -> &mut V {
        let (slot, len) = self.slot(k);
        *len += usize::from(slot.is_none());
        slot.get_or_insert(v)
    }

    /// The entry of `k`, the default inserted when there is none.
    pub fn or_default(&mut self, k: K) -> &mut V
    where
        V: Default,
    {
        let (slot, len) = self.slot(k);
        *len += usize::from(slot.is_none());
        slot.get_or_insert_with(V::default)
    }

    /// `k`'s place in this lowering's layer, the base's entry copied there, with the count.
    fn slot(&mut self, k: K) -> (&mut Option<V>, &mut usize) {
        let slot = match self.own.entry(k) {
            Entry::Occupied(o) => o.into_mut(),
            Entry::Vacant(e) => {
                let v = self.base.get(e.key()).cloned();
                e.insert(v)
            }
        };
        (slot, &mut self.len)
    }

    pub fn remove<Q: Hash + Eq + ?Sized>(&mut self, k: &Q)
    where
        K: Borrow<Q>,
    {
        let held = match self.base.get_key_value(k) {
            Some((key, _)) => !matches!(self.own.insert(key.clone(), None), Some(None)),
            None => matches!(self.own.remove(k), Some(Some(_))),
        };
        self.len -= usize::from(held);
    }

    /// Every entry, the base's not replaced or removed first, in no particular order.
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> + Clone {
        let base = (self.base.iter()).filter(|(k, _)| !self.own.contains_key(*k));
        base.chain((self.own.iter()).filter_map(|(k, v)| Some((k, v.as_ref()?))))
    }

    pub fn keys(&self) -> impl Iterator<Item = &K> + Clone {
        self.iter().map(|(k, _)| k)
    }

    pub fn values(&self) -> impl Iterator<Item = &V> + Clone {
        self.iter().map(|(_, v)| v)
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The table with this lowering's layer made part of the base, which it no longer writes:
    /// what the next lowering over it shares.
    pub fn freeze(self) -> Self {
        if self.own.is_empty() {
            return self;
        }
        let Layered { base, own, len } = self;
        let mut base = Arc::unwrap_or_clone(base);
        for (k, v) in own {
            match v {
                Some(v) => _ = base.insert(k, v),
                None => _ = base.remove(&k),
            }
        }
        Layered {
            base: Arc::new(base),
            own: HashMap::new(),
            len,
        }
    }
}

impl<K: Hash + Eq + Clone> Layered<K, ()> {
    /// Adds `k` to a set; whether it was absent.
    pub fn add(&mut self, k: K) -> bool {
        let before = self.len;
        self.insert(k, ());
        self.len > before
    }
}

impl<K, V, Q> Index<&Q> for Layered<K, V>
where
    K: Hash + Eq + Clone + Borrow<Q>,
    V: Clone,
    Q: Hash + Eq + ?Sized,
{
    type Output = V;

    fn index(&self, k: &Q) -> &V {
        self.get(k).expect("an entry of the table")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn table(
        base: &[(&str, i32)],
        own: impl FnOnce(&mut Layered<String, i32>),
    ) -> Layered<String, i32> {
        let mut t = Layered::default();
        for (k, v) in base {
            t.insert(k.to_string(), *v);
        }
        let mut t = t.freeze();
        own(&mut t);
        t
    }

    fn sorted(t: &Layered<String, i32>) -> Vec<(String, i32)> {
        let mut out: Vec<(String, i32)> = t.iter().map(|(k, v)| (k.clone(), *v)).collect();
        out.sort();
        out
    }

    /// A write over a frozen base reads as the one table it stands for, and leaves the base,
    /// which a second lowering shares, as it was.
    #[test]
    fn writes_over_a_frozen_base_read_as_one_table_and_leave_it() {
        let base = table(&[("a", 1), ("b", 2), ("c", 3)], |_| {});
        let mut t = base.clone();
        *t.get_mut("a").expect("in the base") += 10;
        t.remove("b");
        t.insert("d".into(), 4);
        *t.or_default("e".into()) += 5;
        *t.or_default("c".into()) += 30;
        assert_eq!(*t.or_insert("a".into(), 0), 11);
        t.remove("d");
        let read = sorted(&t);
        assert_eq!(read, [("a".into(), 11), ("c".into(), 33), ("e".into(), 5)]);
        assert_eq!(t.len(), 3);
        assert!(!t.contains_key("b") && !t.contains_key("d") && t.get("b").is_none());
        assert_eq!(sorted(&t.clone().freeze()), read);
        let shared = [("a".into(), 1), ("b".into(), 2), ("c".into(), 3)];
        assert_eq!(sorted(&base), shared);
        assert_eq!(base.len(), 3);
        let mut set: Layered<String, ()> = Layered::default();
        assert!(set.add("x".into()) && !set.add("x".into()));
        let mut set = set.freeze();
        assert!(!set.add("x".into()) && set.add("y".into()));
        assert_eq!(set.len(), 2);
        // A base entry removed and written again counts once more, in the table and in a set.
        let mut back = base.clone();
        back.remove("b");
        back.insert("b".into(), 20);
        assert_eq!((back.len(), back.get("b")), (3, Some(&20)));
        set.remove("x");
        assert!(set.add("x".into()) && set.len() == 2);
        let mut alone: Layered<String, i32> = Layered::default();
        alone.insert("k".into(), 1);
        *alone.get_mut("k").expect("its own entry") += 1;
        alone.remove("k");
        assert!(alone.is_empty() && alone.get("k").is_none());
    }
}
