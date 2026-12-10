// corpus.md §5.W.1 R-div-eq-then-zero ❌ R-OverflowFact
// The `then` branch of `n == 0u32` knows `n` is zero, so `div_proved(a, n)` there is refused; unchecked with `n = 0u32` the `fact` monitor fires.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
pub fn d(a: u32, n: u32) -> u32 {
    if n == 0u32 { div_proved(a, n) } else { 0u32 }
}
fn main() -> u32 {
    d(10u32, 0u32)
}
