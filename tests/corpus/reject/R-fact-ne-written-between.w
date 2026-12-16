// corpus.md §5.W.1 R-fact-ne-written-between ❌ R-EntryFact: a write of `i` after the `else` of `i == bytes_len(t)` forgets `i != bytes_len(t)` as it forgets a bound (R-OverflowFact clause 7), and a later `i <= bytes_len(t)` alone does not give `i < bytes_len(t)`; run unchecked with `j` at the length it reads past `t` and fires the `fact` monitor
//~ ERROR R-EntryFact @7
//~ UNCHECKED violation fact
pub fn at(t: &Slice u8, i: usize, j: usize) -> u8 {
    if i == bytes_len(t) { 0u8 } else {
        i = j;
        if i <= bytes_len(t) { byte_at(t, i) } else { 0u8 }
    }
}
fn main() -> u8 { at(b"abc", 1usize, 3usize) }
