// corpus.md §5.W.17 R-canon-foreign-direct ❌ R-Canon: R-canon-foreign-installed with the canonical capability installed and used in an unlimited `main`
// A canonical clause's own code runs within the trait row and `diverge` (R-Canon clause 7) wherever it runs: each clause of a canonical capability is an extent within that row (decision 7113). Unchecked, `effect-row` fires where the extern call runs inside the clause.
//~ ERROR R-Canon @9
//~ UNCHECKED violation effect-row
extern "C" fn cmp_c(a: Int, b: Int) -> Bool { a < b }
effect Less<Self_> { tail op less(__self: &Self_, other: &Self_) -> Bool terminates; }
struct K: forget copy { k: Int }
handler Less__K for Less<K> { tail less(__self: &K, other: &K) { cmp_c(__self.k, other.k) } }
canon Less<K> = Less__K;
fn main() -> Int {
    let x = K { k: 1 };
    let y = K { k: 2 };
    with h = canon Less<K> { if h.less(&x, &y) { 1 } else { 0 } }
}
