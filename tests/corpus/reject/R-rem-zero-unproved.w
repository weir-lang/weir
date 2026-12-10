// corpus.md §5.W.1 R-rem-zero-unproved ❌ R-OverflowFact
// With no fact that `b` is nonzero, `rem_proved(a, b)` is refused; unchecked with `b = 0u32` the `fact` monitor fires.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
pub fn r(a: u32, b: u32) -> u32 {
    rem_proved(a, b)
}
fn main() -> u32 {
    r(10u32, 0u32)
}
