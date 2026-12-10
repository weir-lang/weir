// corpus.md §5.W.1 A-type-range-sub-zero ✅ R-OverflowFact
// With no fact about `a`, the type range `0 ≤ a` and the literal `0u32 ≤ 0` bound `a − 0` in `u32`, so `sub_proved(a, 0u32)` is accepted; the result is 7.
//~ OUTCOME value 7
fn f(a: u32) -> u32 {
    sub_proved(a, 0u32)
}
fn main() -> u32 {
    f(7u32)
}
