// corpus.md §5.W.1 R-overflow-two-vars ❌ R-OverflowFact
// Two unrelated locals give no fact that `a + b` fits, so `add_proved(a, b)` is rejected; unchecked with `a = b = u32::MAX` the `fact` monitor fires.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn add2(a: u32, b: u32) -> u32 {
    add_proved(a, b)
}
fn main() -> u32 {
    add2(4294967295u32, 1u32)
}
