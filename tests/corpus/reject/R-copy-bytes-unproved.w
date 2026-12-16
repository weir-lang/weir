// corpus.md §5.Z.2 R-copy-bytes-unproved ❌ R-EntryFact: `copy_bytes` without `[p]` from a 3-byte view into a 4-byte one: `3 == 4` is not entailed (decision 4501)
// The `[p]` form would be accepted and panic. Run unchecked, the `fact` monitor fires at the copy.
//~ ERROR R-EntryFact @8
//~ UNCHECKED violation fact
fn main() -> Int {
    let d: Array[4] u8 = array_repeat(0u8, 4);
    let s: Array[3] u8 = array_repeat(0u8, 3);
    copy_bytes(array_view_mut(&mut d), array_view(&s));
    1
}
