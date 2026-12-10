// corpus.md §5.K.194 R-mut-chksimd-select-types ❌ W-Type: `simd_select` between a `Simd[4] i32` and a `Simd[4] i64`: both vectors have the type the mask masks (decision 3886)
// Decision 3886's survivor deleting `simd_operand_hint`'s `(Select, 2)` arm: the hint is the only check of the third operand; under the mutant the `i64` vector was accepted. Static only (systems.md §18.2).
//~ ERROR W-Type @8
fn main() -> Int {
    let a = simd_splat<Simd[4] i32>(1i32);
    let b = simd_splat<Simd[4] i64>(2i64);
    let m = simd_eq(a, a);
    let c = simd_select(m, a, b);
    from<i32, Int>(simd_reduce_add(c))
}
