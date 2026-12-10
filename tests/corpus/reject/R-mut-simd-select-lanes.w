// corpus.md §5.K.194 R-mut-simd-select-lanes ❌ W-Type: `simd_select` of a `Simd[2] i32` and a `Simd[2] i64` is ill-typed; run unchecked, the select finds its vectors of different lane types and the run is ill-formed (decision 3886)
// Kills `simd_op`'s mutant replacing the first `||` with `&&` in `simd_select`'s operand-agreement test: with equal lane counts the lane types go unchecked and the run returns a value.
//~ ERROR W-Type @9
//~ UNCHECKED ill-formed
fn main() -> Int {
    let a = simd_splat<Simd[2] i32>(1i32);
    let b = simd_splat<Simd[2] i64>(2i64);
    let m = simd_eq(a, a);
    sat<i32, Int>(simd_reduce_add(simd_select(m, a, b)))
}
