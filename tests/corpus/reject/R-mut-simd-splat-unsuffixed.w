// corpus.md §5.K.194 R-mut-simd-splat-unsuffixed ❌ R-EntryFact: `simd_lane(v, 2)` on two lanes; run unchecked, the splat of the unsuffixed `3` (an `Int`, no checker typing it) still makes an `i32` lane and the run reaches the lane index the fact monitor catches (decision 3886)
// Kills `lane_of`'s mutant deleting the `(Lane::Int(it), Value::Int(x))` arm: the unchecked splat of an `Int` is then ill-formed before the monitor fires. A checked run types the literal `i32`, so only the unchecked run reaches the arm.
//~ ERROR R-EntryFact @7
//~ UNCHECKED violation fact
fn main() -> Int {
    let v = simd_splat<Simd[2] i32>(3);
    from<i32, Int>(simd_lane(v, 2usize))
}
