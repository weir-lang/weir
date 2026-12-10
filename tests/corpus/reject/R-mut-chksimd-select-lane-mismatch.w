// corpus.md §5.K.194 R-mut-chksimd-select-lane-mismatch ❌ W-Type: `simd_select` of a `Mask[4] f32` between two `Simd[4] i32` vectors: the lane counts agree, the lane types do not (decision 3886)
// Decision 3886's survivor `m.n != v.n || m.lane != v.lane` → `&&` in `simd_result`: a mask fits its vectors only when both agree; under the mutant a mismatch in the lane type alone was accepted. Static only (systems.md §18.2).
//~ ERROR W-Type @8
fn main() -> Int {
    let v = simd_splat<Simd[4] i32>(1i32);
    let f = simd_splat<Simd[4] f32>(1.0f32);
    let m = simd_eq(f, f);
    from<i32, Int>(simd_reduce_add(simd_select(m, v, v)))
}
