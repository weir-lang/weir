// corpus.md §5.W.22 R-simd-shift-proved-per-lane ❌ W-Type, R-OverflowFact: `shr_proved` takes one amount of the lane type for every lane, never a vector of amounts, which no fact bounds (W-Type at the amount, and R-OverflowFact at the call, the amount being no value of the fragment); `shr[p]` takes either
//~ ERROR W-Type @8
//~ ERROR R-OverflowFact @8
// Static only (decision 7424).
fn main[p: Panic]() -> Int {
    let v = simd_splat<Simd[4] u8>(200u8);
    let k = simd_splat<Simd[4] u8>(4u8);
    let a = shr_proved(v, k);
    let b = shr[p](v, k);
    from<u8, Int>(simd_reduce_add(b))
}
