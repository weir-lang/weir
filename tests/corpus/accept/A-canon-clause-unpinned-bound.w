// corpus.md §5.K.207 A-canon-clause-unpinned-bound ✅ a canonical handler whose capability is bound `unpinned` serves its trait
// What a clause of the trait's row runs is judged where it is installed. (decision 16724).
//~ OUTCOME value 5
effect Get<T = Int> { tail op get() -> T; }
effect Show<Self_> { tail op show(x: &Self_) -> Int row { Get }; }
struct K: forget { k: Int }
handler ShowK[b: Get unpinned] for Show<K> { tail show(x: &K) { b.get() } }
canon Show<K> = ShowK;
handler GI(v: Int) for Get { tail get() { self.v } }
fn main() -> Int { let k = K { k: 1 }; with gi = GI(5) { with h = canon Show<K>[gi] { h.show(&k) } } }
