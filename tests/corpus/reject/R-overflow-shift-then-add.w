// corpus.md §5.W.1 R-overflow-shift-then-add ❌ R-OverflowFact
// `i = add_proved(i, 1u32)` keeps only `i ≤ n` (the shift of `i < n`), so the second `add_proved` is refused; unchecked with `i = u32::MAX − 1`, `n = u32::MAX` the `fact` monitor fires.
//~ ERROR R-OverflowFact @7
//~ UNCHECKED violation fact
fn f(i0: u32, n: u32) -> u32 {
    let i = i0;
    if i < n { i = add_proved(i, 1u32); add_proved(i, 1u32) } else { 0u32 }
}
fn main() -> u32 {
    f(4294967294u32, 4294967295u32)
}
