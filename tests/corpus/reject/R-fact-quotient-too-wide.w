// corpus.md §5.W.1 R-fact-quotient-too-wide ❌ R-EntryFact: a quotient `i / 2` under `i < 66` is at most 32, which does not prove an index into 32 slots
// Clause 18 bounds `div_proved(i, 2usize)` by `65 / 2`, 32 (decision 9591), one past A-fact-quotient-bounds' `i < 64`. Unchecked, `65 / 2` reads slot 32 and fires `fact`.
//~ ERROR R-EntryFact @6
//~ UNCHECKED violation fact
fn half(b: &Array[32] u64, i: usize) -> u64 {
    if i < 66usize { array_get(b, div_proved(i, 2usize)) } else { 0u64 }
}
fn main() -> u64 {
    let b = array_repeat(6u64, 32usize);
    half(&b, 65usize)
}
