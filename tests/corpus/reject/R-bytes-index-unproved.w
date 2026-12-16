// corpus.md §5.Z.2 R-bytes-index-unproved ❌ R-EntryFact

// `byte_at` without `[p]` is the proved form: its entry fact `i < b.len` must hold, and `4 < 4` does not. Run unchecked, the `fact` monitor fires at the read.
//~ ERROR R-EntryFact @8
//~ UNCHECKED violation fact
fn main() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let v = byte_at(array_view(&b), 4);
    if v == 0u8 { 1 } else { 0 }
}
