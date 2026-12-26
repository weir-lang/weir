// corpus.md §5.W.3 R-simd-lane-of-operator ❌ R-EntryFact: a lane past those of the vector that an operator answers
//~ ERROR R-EntryFact @8
//~ UNCHECKED violation fact
fn main() -> Int {
    let lo = simd_splat<Simd[2] i8>(0i8 -% 100i8);
    let hi = simd_splat<Simd[2] i8>(100i8);
    let d = simd_lane(saturating_sub(lo, hi), 0usize);
    let p = simd_lane(saturating_mul(hi, hi), 16usize);
    from<i8, Int>(d) +% from<i8, Int>(p) *% 1000 }
