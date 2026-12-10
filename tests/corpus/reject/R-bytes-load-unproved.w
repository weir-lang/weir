// corpus.md §5.Z.2 R-bytes-load-unproved ❌ R-EntryFact
// The word built-ins without `[p]` are proved forms: each call must entail `at + size_of(T) <= len`. Eight bytes at 1 of a `Bytes[8]`, four at 5, and two at 0 of a one-byte `Str` do not fit, though each start is in range. Run unchecked, the `fact` monitor fires at the first.
//~ ERROR R-EntryFact @9
//~ ERROR R-EntryFact @10
//~ ERROR R-EntryFact @11
//~ UNCHECKED violation fact
fn main() -> Int {
    let b: Bytes[8] = bytes_new(8);
    let v = load_be<u64>(&b, 1);
    store_le<u32>(&mut b, 5, 1u32);
    let s = str_load_be<u16>("A", 0);
    if v == 0u64 { if s == 0u16 { 1 } else { 0 } } else { 0 }
}
