// corpus.md §5.W.15 R-shift-proved-lower-only ❌ R-OverflowFact
// `shl_proved` needs both `0 <= n` and `n < 64`; `0 <= n` alone leaves the upper bound open, so the shift is refused. Unchecked with `n = 64` the `fact` monitor fires.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
pub fn scale(a: Int, n: Int) -> Int {
    if 0 <= n { shl_proved(a, n) } else { 0 }
}
fn main() -> Int {
    scale(1, 64)
}
