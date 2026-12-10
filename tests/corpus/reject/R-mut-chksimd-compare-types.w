// corpus.md §5.K.194 R-mut-chksimd-compare-types ❌ W-Type: `simd_lt` of a `Simd[4] i32` and a `Simd[4] i64`: a comparison takes two vectors of one `Simd` type (decision 3886)
// Decision 3886's survivor deleting `simd_operand_hint`'s `(Eq | Lt | Le | Gt | Ge, 1)` arm: the hint is the only check of the second operand; under the mutant the `i64` vector was accepted. Static only (systems.md §18.2).
//~ ERROR W-Type @7
fn main() -> Int {
    let a = simd_splat<Simd[4] i32>(1i32);
    let b = simd_splat<Simd[4] i64>(2i64);
    let m = simd_lt(a, b);
    sat<usize, Int>(mask_count(m))
}
