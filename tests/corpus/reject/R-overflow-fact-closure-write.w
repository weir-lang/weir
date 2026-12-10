// corpus.md §5.W.1 R-overflow-fact-closure-write ❌ R-OverflowFact
// A closure that assigns `a` is created before the test, so the fact `a < n` is dropped and `add_proved(a, 1u32)` is rejected; unchecked, `set()` writes `u32::MAX` and the `fact` monitor fires.
//~ ERROR R-OverflowFact @7
//~ UNCHECKED violation fact
fn g(a: u32, n: u32) -> u32 {
    let set = || -> Unit { a = 4294967295u32 };
    if a < n { set(); add_proved(a, 1u32) } else { 0u32 }
}
fn main() -> u32 {
    g(0u32, 5u32)
}
