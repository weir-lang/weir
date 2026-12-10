// corpus.md §5.W.1 R-overflow-fact-killed ❌ R-OverflowFact
// The assignment `a = n` replaces the fact `a < n`, so `add_proved(a, 1u32)` is rejected; unchecked with `n = u32::MAX` it overflows and the `fact` monitor fires.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn f(a: u32, n: u32) -> u32 {
    if a < n { a = n; add_proved(a, 1u32) } else { 0u32 }
}
fn main() -> u32 {
    f(0u32, 4294967295u32)
}
