// corpus.md §5.W.1 R-fact-if-picked-ne-zero ❌ R-OverflowFact: under `n ≠ 3`, `let w = if n < 10 { n } else { 1 }` records `w ≠ 3` on the `then` path (`w = n + 0`), never `w ≠ 0`, so `div_proved(100, w)` is refused; run unchecked with `n = 0` it divides by zero and fires the `fact` monitor (decision 9991)
// `Facts::copy_ne` offsets each disequality by the value's constant (the mutant multiplying by it recorded `w ≠ 0`, decision 9998).
//~ ERROR R-OverflowFact @8
//~ UNCHECKED violation fact
fn q(n: Int) -> Int {
    if n == 3 { 0 } else {
        let w = if n < 10 { n } else { 1 };
        div_proved(100, w)
    }
}
fn main() -> Int { q(0) }
