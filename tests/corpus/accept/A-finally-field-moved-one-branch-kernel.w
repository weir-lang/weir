// corpus.md §5.K.6 A-finally-field-moved-one-branch-kernel ✅ W-Move

// `finally` moves a field that needs no destruction in one branch only: the join may leave it owned or not, which nothing reads. `check₂` is stricter (its join asks the branches' `self` to own the same fields; decision 858). Value 4.
//~ OUTCOME value 4
enum Opt: forget { Full(Int), Empty }
effect E { tail op go() -> Unit; }
handler H(e: Opt) for E {
    tail go() { () }
    finally[c] { if coin() { let t = self.e; () } else { () } }
}
fn main() -> Int { with h = H(Full(4)) { 4 } }
