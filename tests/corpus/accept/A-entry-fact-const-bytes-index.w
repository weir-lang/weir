// corpus.md §5.K.207 A-entry-fact-const-bytes-index ✅ R-EntryFact: `byte_at` at the last byte of a `const` of bytes, whose length is the text's: R-entry-fact-const-bytes-index's neighbour
// Value 107.
//~ OUTCOME value 107
const A: Str = "kkkk";
const B: &Slice u8 = str_bytes(A);
fn main() -> Int { from<u8, Int>(byte_at(B, 3usize)) }
