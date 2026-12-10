// corpus.md §5.W.22 A-simd-reduce-pairwise ✅ a float `simd_reduce_add` adds pairwise, lane `k` with lane `k + n/2`: `[1e16, 1, -1e16, 1]` sums to `(1e16 + -1e16) + (1 + 1) = 2.0`, where left to right gives `1.0`
// The order is the meaning, so interpreter and native code give one value at every optimisation level (systems.md §18.2, design decision 71). `fmin` reduction ignores a NaN lane (IEEE 754-2019 `minimumNumber`); `fis_nan` gives a `Mask`.
//~ OUTCOME value 2.0
fn main() -> f64 {
    let v = simd_with_lane(simd_with_lane(simd_splat<Simd[4] f64>(1.0), 0usize, 1e16), 2usize, fneg(1e16));
    let n = simd_with_lane(simd_splat<Simd[4] f64>(5.0), 3usize, fdiv(0.0, 0.0));
    let lo = simd_reduce_min(n);
    let nans = if mask_any(fis_nan(n)) { 0.0 } else { 100.0 };
    fadd(fadd(simd_reduce_add(v), fsub(lo, 5.0)), nans)
}
