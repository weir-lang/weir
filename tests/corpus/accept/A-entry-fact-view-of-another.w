// corpus.md §5.K.207 A-entry-fact-view-of-another ✅ R-EntryFact: a view assigned from another local's slice has that one's length less the cut, which the assignment does not change
// A-entry-fact-view-of-itself's neighbour (decision 16430).
//~ OUTCOME value 98
fn rest(b: &Slice u8) -> u8 {
    let v = b"";
    if 1usize < bytes_len(b) {
        v = slice(b, 1usize, bytes_len(b));
        byte_at(v, 0usize)
    } else { 0u8 }
}
fn main() -> Int { from<u8, Int>(rest(b"ab")) +% from<u8, Int>(rest(b"a")) }
