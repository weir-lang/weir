// corpus.md §5.W.1 R-fact-if-picked-ne-offset ❌ R-OverflowFact: under `n ≠ 3`, `let w = if n < 5 { add_proved(n, 1) } else { 7 }` records `w ≠ 4` on the `then` path, never `w ≠ 2`, so `div_proved(100, sub_proved(w, 2))` is refused; run unchecked with `n = 1` it divides by zero and fires the `fact` monitor (decision 9991)
// `Facts::copy_ne` adds the value's constant to each disequality (the mutant subtracting it recorded `w ≠ 2`, decision 9998).
//~ ERROR R-OverflowFact @10
//~ UNCHECKED violation fact
fn q(n: Int) -> Int {
    if n == 3 { 0 } else {
        if n >= 1 {
            if n < 10 {
                let w = if n < 5 { add_proved(n, 1) } else { 7 };
                div_proved(100, sub_proved(w, 2))
            } else { 0 }
        } else { 0 }
    }
}
fn main() -> Int { q(1) }
