// corpus.md §5.K.194 R-mut-chksimd-lane-index-type ❌ W-Type: `simd_lane(v, 1i32)`: a lane index is a `usize` (decision 3886)
// Decision 3886's survivor deleting `simd_operand_hint`'s `(Lane | WithLane, 1) | (Load | Store, 1)` arm: the hint is the only check of the index's type; under the mutant the `i32` index was accepted. Static only (systems.md §18.2).
//~ ERROR W-Type @6
fn main() -> Int {
    let v = simd_splat<Simd[4] i32>(1i32);
    from<i32, Int>(simd_lane(v, 1i32))
}
