// corpus.md §5.W.4 A-drops-undeclared-with-not-destroyed ✅ R-TypeBound clause 9: a `with` of a handler whose clauses never destroy its `K` admits a `K` bounded `drops {f}`
// `Same`'s clause only reads its `&K`s, so its summary destroys no type parameter and the `with` checks no undeclared `drops` bound of `K` (`insert`'s `K` is `drops {f}`; was R-TypeBound at the `with`, std's `EqKeysAlloc` workaround, decision 3840).
//~ OUTCOME value 1
struct P: forget { x: Int }
effect KEq<K> { tail op key_eq(a: &K, b: &K) -> Bool; }
handler Same<K> for KEq<K> { tail key_eq(a: &K, b: &K) { true } }
fn find<K>[e: KEq<K>](k: &K) -> Bool { e.key_eq(k, k) }
fn insert<K: drops {f}>[f: Free](k: K) -> Bool {
    let r = with e = Same<K> { find<K>[e](&k) };
    destroy k;
    r
}
fn main[a: Alloc, f: Free]() -> Int {
    if insert<Box[_] P>[f](new[a] P { x: 1 }) { 1 } else { 0 }
}
