// corpus.md §5.W.1 R-fact-conditional-max ❌ R-EntryFact: `if i < j { j } else { i }` is at least `i` and `j` but at most neither, so `j < 32` does not prove `b[k]`
// Clause 19 keeps of a conditional only the bounds both branches entail (decision 9592): the `else` branch's `i` exceeds `j`. Unchecked, `max(40, 3)` reads past the end and fires `fact`.
//~ ERROR R-EntryFact @7
//~ UNCHECKED violation fact
fn top(b: &Array[32] u64, i: usize, j: usize) -> u64 requires j < 32 {
    let k = if i < j { j } else { i };
    array_get(b, k)
}
fn main() -> u64 {
    let b = array_repeat(3u64, 32usize);
    top(&b, 40usize, 3usize)
}
