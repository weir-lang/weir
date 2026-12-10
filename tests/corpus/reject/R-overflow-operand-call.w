// corpus.md §5.W.1 R-overflow-operand-call ❌ R-OverflowFact
// A call as the operand gives no fact about its result, so `add_proved(f(x), 1u32)` is rejected; unchecked with `x = u32::MAX` the `fact` monitor fires.
//~ ERROR R-OverflowFact @9
//~ UNCHECKED violation fact
fn id(x: u32) -> u32 {
    x
}
fn g(x: u32) -> u32 {
    add_proved(id(x), 1u32)
}
fn main() -> u32 {
    g(4294967295u32)
}
