// corpus.md §5.Z.2 R-bytes-store-vector-shared ❌ W-Type
// A vector store writes its window as a scalar one does, so it needs a `&mut Slice u8`: through a shared `&Slice u8` it is a type error, with `[p]` or without.
//~ ERROR W-Type @9
//~ ERROR W-Type @10
//~ UNCHECKED ill-formed
fn main[p: Panic]() -> Int {
    let b: Array[16] u8 = array_repeat(0u8, 16);
    let v = simd_splat<Simd[16] u8>(1u8);
    store_le(array_view(&b), 0, v);
    store_be<Simd[4] u32>[p](array_view(&b), 0, simd_splat<Simd[4] u32>(2u32));
    0
}
