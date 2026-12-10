// corpus.md §5.W.1 R-div-zero-unproved ❌ R-OverflowFact
// `div_proved` with no fact that `b` is nonzero is rejected in a `pub` function, as in a private one, where the report offers `requires b != 0`; run unchecked with `b = 0u32`, the `fact` monitor fires.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
pub fn q(a: u32, b: u32) -> u32 {
    div_proved(a, b)
}
fn main() -> u32 {
    q(10u32, 0u32)
}
