// corpus.md §5.W.22 A-simd-lanes-match-scalar ✅ each vector operation is its scalar one per lane: splat, `simd_with_lane`, `+%`, a comparison to a `Mask`, `mask_bits`, `mask_first`, `simd_reduce_add`, `simd_reverse` and `simd_lane`, and float `fsqrt`/`fmul` lane by lane
// `c = [6, 6, 13, 6]`: its sum is 31; `c > 6` is lane 2 alone (bits 4, first set lane 2); reversed, lane 1 is 13; `sqrt(2)²` per lane is `2.0000000000000004`, whose pairwise sum truncates to 4. Value `4·10⁸ + 2·10⁶ + 13·10⁴ + 4·100 + 31` (systems.md §18, design decision 71).
//~ OUTCOME value 402130431
fn main() -> Int {
    let a = simd_splat<Simd[4] i32>(3i32);
    let b = simd_with_lane(a, 2usize, 10i32);
    let c = b +% a;
    let m = simd_gt(c, simd_splat<Simd[4] i32>(6i32));
    let bits = mask_bits(m);
    let f = match mask_first(m) { Some(k) => k, None => 99usize };
    let s = simd_reduce_add(c);
    let r = simd_lane(simd_reverse(c), 1usize);
    let x = fsqrt(simd_splat<Simd[2] f64>(2.0));
    let y = simd_reduce_add(fmul(x, x));
    from<i32, Int>(s) +% sat<u64, Int>(bits) *% 100 +% from<i32, Int>(r) *% 10000 +% sat<usize, Int>(f) *% 1000000 +% sat<f64, Int>(y) *% 100000000
}
