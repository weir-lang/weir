// corpus.md §5.W.1 R-overflow-fact-mut-borrow ❌ R-OverflowFact
// Taking `&mut a` drops the fact `a < n`, so `add_proved(a, 1u32)` after `bump` is rejected; unchecked, `bump` writes `u32::MAX` and the `fact` monitor fires.
//~ ERROR R-OverflowFact @9
//~ UNCHECKED violation fact
fn bump(p: &mut u32) -> Unit {
    *p = 4294967295u32
}
fn g(a: u32, n: u32) -> u32 {
    if a < n { bump(&mut a); add_proved(a, 1u32) } else { 0u32 }
}
fn main() -> u32 {
    g(0u32, 5u32)
}
