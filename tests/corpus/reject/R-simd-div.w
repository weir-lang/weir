// corpus.md §5.W.22 R-simd-div ❌ W-Type: `div` does not take vectors: lane-wise division is not in §18.2
//~ ERROR W-Type @8
// Static only (systems.md §18, design decision 71).
fn main[p: Panic]() -> Int {
    let v = simd_splat<Simd[4] i32>(6i32);
    let w = simd_splat<Simd[4] i32>(2i32);
    from<i32, Int>(simd_reduce_add(
        div[p](v, w)))
}
