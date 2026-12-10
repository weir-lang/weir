// corpus.md §5.W.22 R-simd-shift-literal-width ❌ R-OverflowFact
// A literal amount needs no fact only when it lies in `0..bits` of the lane type: `8` is past the width of a `u8` lane, though in `u8`'s range, so `shl_proved` is refused (decision 7424). Unchecked the `fact` monitor fires.
//~ ERROR R-OverflowFact @6
//~ UNCHECKED violation fact
fn main() -> Int {
    let v = shl_proved(simd_splat<Simd[16] u8>(1u8), 8u8);
    from<u8, Int>(simd_reduce_add(v))
}
