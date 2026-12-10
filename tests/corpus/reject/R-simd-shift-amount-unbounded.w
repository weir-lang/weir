// corpus.md §5.W.22 R-simd-shift-amount-unbounded ❌ R-OverflowFact
// A vector shifted by one amount needs what the scalar shift needs, `0 <= k` and `k < 8` for `u8` lanes (decision 7424): with no fact bounding `k` the shift is refused. Unchecked with `k = 8` the `fact` monitor fires.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
pub fn hi(v: Simd[16] u8, k: u8) -> Simd[16] u8 {
    shr_proved(v, k)
}
fn main() -> Int {
    from<u8, Int>(simd_reduce_add(hi(simd_splat<Simd[16] u8>(200u8), 8u8)))
}
