// corpus.md §5.W.22 R-simd-shift-amount-type ❌ W-Type: one amount for every lane has the lane type (a scalar shift's may have any unsigned type, decision 9422, a vector's not): a `u16` amount does not shift `u8` lanes
//~ ERROR W-Type @6
// Static only (decision 7424).
fn main[p: Panic]() -> Int {
    let v = simd_splat<Simd[4] u8>(200u8);
    let a = shr[p](v, 4u16);
    from<u8, Int>(simd_reduce_add(a))
}
