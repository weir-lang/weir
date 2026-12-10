// corpus.md §5.Z.2 R-bytes-load-vector-mask ❌ W-Type
// A window's `T` is a fixed-width integer or a `Simd` vector: a `Mask`, whose in-memory lanes are a layout and not a byte order, is neither, loaded or stored.
//~ ERROR W-Type @8
//~ ERROR W-Type @9
//~ UNCHECKED ill-formed
fn main[p: Panic]() -> Int {
    let b: Bytes[16] = bytes_new(16);
    let m = load_le<Mask[4] u32>[p](&b, 0);
    store_be[p](&mut b, 0, simd_eq(simd_splat<Simd[4] u32>(0u32), simd_splat<Simd[4] u32>(0u32)));
    0
}
