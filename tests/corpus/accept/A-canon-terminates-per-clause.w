// corpus.md §5.W.17 A-canon-terminates-per-clause ✅ R-Canon: the recursion check reads each clause apart: a `terminates` clause on no cycle, and a cycle only through an op not declared `terminates`, are accepted (decision 3815; formerly R-Canon)
// Clause 9's graph has a node per clause, and an installation's edges go to the clauses of the ops performed on it. `EqK`'s `eq` hands `eq` a field of `*__self` (descending, a cycle that ends), and its `zero` hands `eq` a fresh local, which no clause reaches back from, since nothing performs `zero`; `ShowK`'s `wait` installs `Show` and performs `wait` on its own argument, a cycle that need not end, but `wait` is not `terminates`, so the cycle gives `ShowK` `diverge` (R-NoAmbient clause 1), which the trait bound's row holds too, and `width` lies on no cycle (R-Canon clauses 6 and 9). Before, each handler lay on a call-graph cycle and both declarations were R-Canon. Value 1.
//~ OUTCOME value 1
effect Eq<Self_> {
    tail op eq(__self: &Self_, o: &Self_) -> Bool terminates;
    tail op zero(__self: &Self_) -> Bool terminates;
}
handler EqInt for Eq<Int> {
    tail eq(__self: &Int, o: &Int) { *__self == *o }
    tail zero(__self: &Int) { *__self == 0 }
}
canon Eq<Int> = EqInt;
effect Show<Self_> {
    tail op width(__self: &Self_) -> Int terminates;
    tail op wait(__self: &Self_) -> Int;
}
struct K: forget copy { k: Int }
handler EqK for Eq<K> {
    tail eq(__self: &K, o: &K) { with h = canon Eq<Int> { h.eq(&__self.k, &o.k) } }
    tail zero(__self: &K) {
        let z = 0;
        with h = canon Eq<Int> { h.eq(&z, &__self.k) }
    }
}
canon Eq<K> = EqK;
handler ShowK for Show<K> {
    tail width(__self: &K) { __self.k }
    tail wait(__self: &K) { with h = canon Show<K> { h.wait(__self) } }
}
canon Show<K> = ShowK;
fn main() -> Int {
    let x = K { k: 0 };
    let y = K { k: 0 };
    let same = with h = canon Eq<K> { h.eq(&x, &y) };
    let zero = with h = canon Eq<K> { h.zero(&x) };
    let w = with h = canon Show<K> { h.width(&x) };
    if same { if zero { w +% 1 } else { 0 } } else { 0 }
}
