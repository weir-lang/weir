// corpus.md §5.K.194 R-mut-chksimd-splat-lane-type ❌ W-Type: `simd_splat<Simd[4] i32>` of an `i64`: the operand has the type argument's lane type (decision 3886)
// Decision 3886's survivors `simd_operand_hint` → `None`, and deleting its `Some(Ty::Simd(_, l))` arm of `lane_of` or its `(SimdOp::Splat, 0)` arm: the hint is the only check of a splat's operand; under each mutant the `i64` was accepted. Static only (systems.md §18.2).
//~ ERROR W-Type @5
fn main() -> Int {
    let v = simd_splat<Simd[4] i32>(1i64);
    from<i32, Int>(simd_reduce_add(v))
}
