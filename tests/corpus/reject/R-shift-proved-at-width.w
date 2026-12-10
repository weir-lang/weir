// corpus.md §5.W.15 R-shift-proved-at-width ❌ R-OverflowFact
// `n <= 64` is not `n < 64` (decision 446): `n = 64` is a shift past the width, so `shl_proved` is refused. Unchecked with `n = 64` the `fact` monitor fires.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
pub fn scale(a: Int, n: Int) -> Int {
    if 0 <= n { if n <= 64 { shl_proved(a, n) } else { 0 } } else { 0 }
}
fn main() -> Int {
    scale(1, 64)
}
