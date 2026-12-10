// corpus.md §5.W.22 R-simd-mask-mismatch ❌ W-Type: `simd_select` takes the `Mask` of the vectors it selects between
//~ ERROR W-Type @7
// Static only (systems.md §18, design decision 71).
fn main() -> Int {
    let v = simd_splat<Simd[4] i32>(1i32);
    let m = simd_eq(simd_splat<Simd[2] f64>(1.0), simd_splat<Simd[2] f64>(1.0));
    from<i32, Int>(simd_reduce_add(simd_select(m, v, v)))
}
