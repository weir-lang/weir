// corpus.md §5.K.27 A-sub-proved-cond-false-arm ✅ R-OverflowFact
// The condition `if i < n { false } else { true }` is `n ≤ i`, so `sub_proved(i, n)` is accepted in the then-branch; f(5, 3) returns 2.
//~ OUTCOME value 2
fn f(i: u32, n: u32) -> u32 {
    if (if i < n { false } else { true }) { sub_proved(i, n) } else { 0u32 }
}
fn main() -> u32 {
    f(5u32, 3u32)
}
