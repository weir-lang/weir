// corpus.md §5.K.28 A-div-ne-zero-rhs ✅ R-OverflowFact
// The else-branch of `n == 0u32` pins the divisor nonzero, so `div_proved(a, n)` is accepted; the result is 5.
//~ OUTCOME value 5
fn d(a: u32, n: u32) -> u32 {
    if n == 0u32 { 0u32 } else { div_proved(a, n) }
}
fn main() -> u32 {
    d(10u32, 2u32)
}
