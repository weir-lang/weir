// corpus.md §5.W.22 R-simd-lane-range ❌ R-EntryFact: `simd_lane(v, 4)` on four lanes: lane indices are proved below the lane count
//~ ERROR R-EntryFact @7
// Static only (systems.md §18, design decision 71).
fn main() -> Int {
    let v = simd_splat<Simd[4] i32>(1i32);
    from<i32, Int>(
        simd_lane(v, 4usize)
    )
}
