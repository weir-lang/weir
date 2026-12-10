// corpus.md §5.W.1 R-overflow-fact-or-write ❌ R-OverflowFact: `c || d` keeps `c`'s facts in its `else` only when evaluating `d` writes nothing
// `d` sets `i` to 7 after `n <= i` was found false, so `i < n` no longer holds in the `else` and `sub_proved(n, i)` has no fact; unchecked, f(0, 5) computes 5 − 7 and the `fact` monitor fires (decision 689).
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn f(i: u32, n: u32) -> u32 {
    if if n <= i { true } else { i = 7u32; false } { 0u32 } else { sub_proved(n, i) }
}
fn main() -> u32 { f(0u32, 5u32) }
