// corpus.md §5.Z.2 R-bytes-load-vector-unproved ❌ R-EntryFact
// A vector window without `[p]` must entail `at + n * size(T) <= len`, the whole vector's bytes, not its first lane's: sixteen bytes at 8 of a `Array[16] u8`, eight at 12, and eight at 0 of a four-byte `Str` do not fit, though each first lane does. Run unchecked, the `fact` monitor fires at the first.
//~ ERROR R-EntryFact @9
//~ ERROR R-EntryFact @10
//~ ERROR R-EntryFact @11
//~ UNCHECKED violation fact
fn main() -> Int {
    let b: Array[16] u8 = array_repeat(0u8, 16);
    let v = load_le<Simd[4] u32>(array_view(&b), 8);
    store_be(array_view_mut(&mut b), 12, simd_splat<Simd[2] f32>(1.0f32));
    let s = str_load_le<Simd[4] u16>("ABCD", 0);
    if mask_all(simd_eq(v, v)) { if simd_lane(s, 0usize) == 0u16 { 1 } else { 0 } } else { 0 }
}
