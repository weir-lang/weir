// corpus.md §5.W.1 R-fact-from-bound-short ❌ R-EntryFact: a lossless `from` is its operand's value and no more, so `c < 17` does not prove `from<u8, usize>(c)` an index into 16 slots
// A-fact-bitand-shift-bounds' `digit` with its test one too wide: clause 18 makes `j` the value `c` (decision 9590), bounded by `16`. `pub`, so no entry fact is inferred. Unchecked, `c = 16` reads slot 16 and fires `fact`.
//~ ERROR R-EntryFact @7
//~ UNCHECKED violation fact
pub fn digit(t: &Array[16] u64, c: u8) -> u64 {
    let j = from<u8, usize>(c);
    if c < 17u8 { array_get(t, j) } else { 0u64 }
}
fn main() -> u64 {
    let t = array_repeat(5u64, 16usize);
    digit(&t, 16u8)
}
