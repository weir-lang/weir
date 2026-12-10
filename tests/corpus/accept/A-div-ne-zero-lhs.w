// corpus.md §5.K.28 A-div-ne-zero-lhs ✅ R-OverflowFact
// The else-branch of `0u32 == n` pins the divisor nonzero with the literal on the left, so `div_proved(a, n)` is accepted; the result is 5.
//~ OUTCOME value 5
fn d(a: u32, n: u32) -> u32 {
    if 0u32 == n { 0u32 } else { div_proved(a, n) }
}
fn main() -> u32 {
    d(10u32, 2u32)
}
