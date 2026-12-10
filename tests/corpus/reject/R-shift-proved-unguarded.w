// corpus.md §5.W.15 R-shift-proved-unguarded ❌ R-OverflowFact
// `shl_proved` needs `0 <= n` and `n < 64` established by a dominating `if` (decision 446); with no such fact the shift is refused. Unchecked with `n = 64` the `fact` monitor fires.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
pub fn scale(a: Int, n: Int) -> Int {
    shl_proved(a, n)
}
fn main() -> Int {
    scale(1, 64)
}
