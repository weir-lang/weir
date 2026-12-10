// corpus.md §5.W.1 R-overflow-unproved ❌ R-OverflowFact
// `add_proved` with no fact on `a` is rejected; run unchecked, `f(u32::MAX)` overflows and the `fact` monitor fires.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn f(a: u32) -> u32 {
    add_proved(a, 1u32)
}
fn main() -> u32 {
    f(4294967295u32)
}
