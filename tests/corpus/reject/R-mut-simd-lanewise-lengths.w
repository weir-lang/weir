// corpus.md §5.K.194 R-mut-simd-lanewise-lengths ❌ W-Type: `bit_and` of a `Simd[2] i32` and a `Simd[4] i32` is ill-typed; run unchecked, the lane-wise operation finds its operands of different lane counts and the run is ill-formed (decision 3886)
// Kills `simd_lanewise`'s mutant replacing `||` with `&&` in its operand-agreement test: with equal lane types the lane counts go unchecked and the run returns a value.
//~ ERROR W-Type @8
//~ UNCHECKED ill-formed
fn main() -> Int {
    let a = simd_splat<Simd[2] i32>(1i32);
    let b = simd_splat<Simd[4] i32>(3i32);
    from<i32, Int>(simd_reduce_add(bit_and(a, b)))
}
