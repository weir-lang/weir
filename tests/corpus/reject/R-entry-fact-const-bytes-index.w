// corpus.md §5.K.207 R-entry-fact-const-bytes-index ❌ R-EntryFact: `byte_at` past the end of a `const` of bytes whose length is known: `B` is `str_bytes` of a `const` of three
// With `3usize` for `2usize` alone the call is wrong.
//~ ERROR R-EntryFact @7
//~ UNCHECKED violation fact
const A: Str = "kkk";
const B: &Slice u8 = str_bytes(A);
fn main() -> Int { from<u8, Int>(byte_at(B, 3usize)) }
