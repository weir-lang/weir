// corpus.md §5.Z.2 R-copy-bytes-unproved ❌ R-EntryFact: `copy_bytes` without `[p]` from a 3-byte view into a 4-byte one: `3 == 4` is not entailed (decision 4501)
// The `[p]` form would be accepted and panic. Run unchecked, the `fact` monitor fires at the copy.
//~ ERROR R-EntryFact @8
//~ UNCHECKED violation fact
fn main() -> Int {
    let d: Bytes[4] = bytes_new(4);
    let s: Bytes[3] = bytes_new(3);
    copy_bytes(&mut d, &s);
    1
}
