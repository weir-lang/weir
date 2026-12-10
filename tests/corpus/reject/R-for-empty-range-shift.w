// corpus.md §5.K.149 R-for-empty-range-shift ❌ R-OverflowFact: a counted `for` over `n..5` runs no iteration for `n = 64`, so the body's `n < 5` does not hold after it
// The mutation fuzzer's R-shift-proved-at-width mutant 639359 (`WEIR_MUT_SEED=20261390`), minimised: the loop ended on its back edge's facts, `n <= <for lo> <= k <= 4`, so `shl_proved(a, n)` passed with `n = 64` (decision 1480). Now the loop ends on its entry joined with its back edge, where only `0 <= n` holds.
//~ ERROR R-OverflowFact @8
//~ UNCHECKED violation fact
pub fn scale(a: Int, n: Int) -> Int {
    if 0 <= n {
        for k in n..5 {};
        shl_proved(a, n)
    } else { 0 }
}
fn main() -> Int { scale(1, 64) }
