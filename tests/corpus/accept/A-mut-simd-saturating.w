// corpus.md §5.K.194 A-mut-simd-saturating ✅ `saturating_sub` and `saturating_mul` on `Simd[2] i8` clamp lane by lane: `-100 - 100` is `-128`, `100 * 100` is `127`, where `sub`/`mul` would trap (decision 3886)
// Kills `simd_lanewise`'s mutants deleting the `SaturatingSub` and `SaturatingMul` arms: the built-in then has no `arith` and the run is ill-formed.
//~ OUTCOME value 126872
//~ EVERY value 126872
fn main() -> Int {
    let lo = simd_splat<Simd[2] i8>(0i8 -% 100i8);
    let hi = simd_splat<Simd[2] i8>(100i8);
    let d = simd_lane(saturating_sub(lo, hi), 0usize);
    let p = simd_lane(saturating_mul(hi, hi), 1usize);
    from<i8, Int>(d) +% from<i8, Int>(p) *% 1000
}
