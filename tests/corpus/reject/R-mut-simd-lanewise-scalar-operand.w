// corpus.md §5.K.205 R-mut-simd-lanewise-scalar-operand ❌ W-Type: `bit_and` of a `Simd[4] u8` and a `u8` is ill-typed, as only a shift takes one amount for every lane; run unchecked, the lane-wise operation finds a scalar where no amount is and the run is ill-formed (decision 7528)
// Kills, as of 8eeecf5d, `src/interp/simd.rs:85:22: replace match guard params.get(i).is_some_and(|p| p.amount()) with true in M<'a, 'p, 't>::simd_lanewise`, under which every scalar operand is splat across the lanes and the unchecked run returns value 8.
//~ ERROR W-Type @7
//~ UNCHECKED ill-formed
fn main() -> Int {
    let v = simd_splat<Simd[4] u8>(12u8);
    let a = bit_and(v, 10u8);
    from<u8, Int>(simd_lane(a, 1usize))
}
