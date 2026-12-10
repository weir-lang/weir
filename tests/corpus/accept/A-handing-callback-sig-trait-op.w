// corpus.md §5.V A-handing-callback-sig-trait-op ✅ R-Spawn clause 15: a generic caller hands a callback whose closure performs a trait op on its `K` beside a `&K`; the callback's signature names the storage behind `K`, as `k`'s does, so the receiving code sees them share it (decision 3830; formerly R-Spawn, research/stdlib.md G22)
// Decision 3830. The closure writes the storage behind `K` through `e`'s clauses, whose row is unbounded (R-Spawn clause 22), and `k` reaches it; but `find` calls `eq` as unseen code writing what its signature names (R-Unseen clause 2), so its own check sees the write beside `k` (its summary writes `type K`) and its caller's handing check need not. Decision 2280's minimal program; `std::lockfree`'s `KeyEq<K>` was its workaround. Value 1.
//~ EVERY value 1
effect Same<K> { tail op same(a: &K, b: &K) -> Bool; }
handler IntSame for Same<Int> { tail same(a: &Int, b: &Int) { *a == *b } }
fn find<K>(k: &K, eq: fn(&K, &K) -> Bool) -> Bool { eq(k, k) }
fn by_cap<K>[e: Same<K>](k: &K) -> Bool { find<K>(k, |a: &K, b: &K| -> Bool { e.same(a, b) }) }
fn main() -> Int {
    let k = 3;
    with e = IntSame { if by_cap<Int>[e](&k) { 1 } else { 0 } }
}
