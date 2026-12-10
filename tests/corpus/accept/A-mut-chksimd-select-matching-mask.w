// corpus.md §5.K.194 A-mut-chksimd-select-matching-mask ✅ W-Type: `simd_select` of a `Mask[4] i32` between two `Simd[4] i32` vectors, the mask's lane count and lane type both its vectors' (decision 3886)
// Decision 3886's survivors `m.n != v.n` → `==` and `m.lane != v.lane` → `==` in `simd_result`: the mask matches the vectors it selects between; under either mutant the matching count or lane type reads as a mismatch (W-Type @8). `a = [1, 1, 7, 1]`, `a > 5` is lane 2 alone, so the selection is `[5, 5, 7, 5]`. Value 22.
//~ OUTCOME value 22
fn main() -> Int {
    let a = simd_with_lane(simd_splat<Simd[4] i32>(1i32), 2usize, 7i32);
    let b = simd_splat<Simd[4] i32>(5i32);
    let m = simd_gt(a, b);
    let c = simd_select(m, a, b);
    from<i32, Int>(simd_reduce_add(c))
}
