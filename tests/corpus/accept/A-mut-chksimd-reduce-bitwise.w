// corpus.md §5.K.194 A-mut-chksimd-reduce-bitwise ✅ W-Type: `simd_reduce_and`, `simd_reduce_or` and `simd_reduce_xor` of a vector of integers return its lane type (decision 3886)
// Decision 3886's survivor deleting the `Lane::Int` arm of `simd_reduce_and | or | xor` in `simd_result`: a vector of integers is what the bitwise reductions take; under the mutant every operand was "not a `Simd` vector of integers" (W-Type @9–11). Lanes `[12, 10, 14, 15]`: and 8, or 15, xor 7. Value 81507.
//~ OUTCOME value 81507
fn main() -> Int {
    let a = simd_splat<Simd[4] u8>(12u8);
    let b = simd_with_lane(a, 1usize, 10u8);
    let c = simd_with_lane(b, 2usize, 14u8);
    let v = simd_with_lane(c, 3usize, 15u8);
    let x = simd_reduce_and(v);
    let o = simd_reduce_or(v);
    let e = simd_reduce_xor(v);
    from<u8, Int>(x) *% 10000 +% from<u8, Int>(o) *% 100 +% from<u8, Int>(e)
}
