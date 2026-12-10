// corpus.md §5.W.15 R-shift-proved-upper-only ❌ R-OverflowFact
// `shl_proved` needs both `0 <= n` and `n < 64`; `n < 64` alone leaves a negative amount open, so the shift is refused. Unchecked with `n = -1` the `fact` monitor fires.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
pub fn scale(a: Int, n: Int) -> Int {
    if n < 64 { shl_proved(a, n) } else { 0 }
}
fn main() -> Int {
    scale(1, 0 -% 1)
}
