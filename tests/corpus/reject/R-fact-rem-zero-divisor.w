// corpus.md §5.W.1 R-fact-rem-zero-divisor ❌ R-OverflowFact, R-EntryFact: `x % m` under `m <= 32` alone may divide by zero, and has no bound, so neither the remainder nor the index it feeds is proved
// Clause 17 bounds a remainder only by a divisor the facts make positive (decision 9591). Unchecked, `40 % 0` fires `fact` at the remainder.
//~ ERROR R-OverflowFact @6
//~ ERROR R-EntryFact @6
//~ UNCHECKED violation fact
fn pick(b: &Array[32] u64, x: usize, m: usize) -> u64 requires m <= 32 { array_get(b, rem_proved(x, m)) }
fn main() -> u64 {
    let b = array_repeat(3u64, 32usize);
    pick(&b, 40usize, 0usize)
}
