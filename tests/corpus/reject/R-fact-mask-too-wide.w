// corpus.md §5.W.1 R-fact-mask-too-wide ❌ R-EntryFact: `c & 63` is at most 63, which does not prove an index into 32 slots
// Clause 18 bounds a bitwise `and` by its operand's upper bound, here 63 (decision 9590). Unchecked, `40 & 63` reads past the end and fires `fact`.
//~ ERROR R-EntryFact @5
//~ UNCHECKED violation fact
fn mask(b: &Array[32] u64, c: usize) -> u64 { array_get(b, bit_and(c, 63usize)) }
fn main() -> u64 {
    let b = array_repeat(3u64, 32usize);
    mask(&b, 40usize)
}
