// corpus.md §5.K.194 R-mut-chksimd-with-lane-value-type ❌ W-Type: `simd_with_lane` of an `i64` into a `Simd[4] i32`: the new lane has the vector's lane type (decision 3886)
// Decision 3886's survivor deleting `simd_operand_hint`'s `(WithLane, 2)` arm: the hint is the only check of the new lane's type; under the mutant the `i64` was accepted. Static only (systems.md §18.2).
//~ ERROR W-Type @6
fn main() -> Int {
    let v = simd_splat<Simd[4] i32>(1i32);
    let w = simd_with_lane(v, 0usize, 7i64);
    from<i32, Int>(simd_reduce_add(w))
}
