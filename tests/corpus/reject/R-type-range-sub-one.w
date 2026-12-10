// corpus.md §5.W.1 R-type-range-sub-one ❌ R-OverflowFact
// The type range gives `a ≥ 0` alone, so `sub_proved(a, 1u32)` with no fact about `a` is refused; unchecked with `a = 0` it underflows and the `fact` monitor fires.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn f(a: u32) -> u32 {
    sub_proved(a, 1u32)
}
fn main() -> u32 {
    f(0u32)
}
