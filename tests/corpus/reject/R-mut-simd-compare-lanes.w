// corpus.md §5.K.194 R-mut-simd-compare-lanes ❌ W-Type: `simd_eq` of a `Simd[2] i32` and a `Simd[2] i64` is ill-typed; run unchecked, the comparison finds its operands of different lane types and the run is ill-formed (decision 3886)
// Kills `simd_op`'s mutant replacing `||` with `&&` in the comparisons' operand-agreement test: with equal lane counts the lane types go unchecked and the run returns a value.
//~ ERROR W-Type @8
//~ UNCHECKED ill-formed
fn main() -> Int {
    let a = simd_splat<Simd[2] i32>(1i32);
    let b = simd_splat<Simd[2] i64>(1i64);
    sat<u64, Int>(mask_bits(simd_eq(a, b)))
}
