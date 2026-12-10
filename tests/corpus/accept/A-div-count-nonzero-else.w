// corpus.md §5.K.27 A-div-count-nonzero-else ✅ R-OverflowFact
// The else-branch of `0u32 == count` assumes `count ≠ 0`, so `div_proved(total, count)` is accepted; f(10, 2) returns 5.
//~ OUTCOME value 5
fn f(total: u32, count: u32) -> u32 {
    if 0u32 == count { 0u32 } else { div_proved(total, count) }
}
fn main() -> u32 {
    f(10u32, 2u32)
}
