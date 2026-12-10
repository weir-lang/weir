// corpus.md §5.K.27 R-sub-proved-unordered-add ❌ R-OverflowFact
// `b ≤ a` does not bound `a + b`, so `add_proved(a, b)` is refused; with a = MAX and b = 1 the sum wraps and the `fact` monitor fires unchecked.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn f(a: u32, b: u32) -> u32 {
    if b <= a { add_proved(a, b) } else { 0u32 }
}
fn main() -> u32 {
    f(4294967295u32, 1u32)
}
