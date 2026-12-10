// corpus.md §5.K.27 R-div-literal-zero ❌ R-OverflowFact
// A literal divisor `0u32` is zero, so `div_proved` has no nonzero fact to rely on and is refused; unchecked, the zero divisor fires the `fact` monitor.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn d(a: u32) -> u32 {
    div_proved(a, 0u32)
}
fn main() -> u32 {
    d(10u32)
}
