// corpus.md §5.W.1 R-sub-proved-unordered ❌ R-OverflowFact
// `a ≤ b` does not bound `a − b` from below, so `sub_proved(a, b)` is refused; unchecked with `a = 0`, `b = 1` it underflows and the `fact` monitor fires.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn f(a: u32, b: u32) -> u32 {
    if a <= b { sub_proved(a, b) } else { 0u32 }
}
fn main() -> u32 {
    f(0u32, 1u32)
}
