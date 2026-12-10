// corpus.md §5.K.194 A-mut-simd-compare-masks ✅ `simd_lt` and `simd_le` of `[1, 5, 9, 5]` against `5` give masks `0b0001` and `0b1011`; `mask_all` is false of the second and true of `simd_eq(v, v)` (decision 3886)
// Kills `simd_op`'s mutants deleting the `Lt` or `Le` arm (both become `simd_ge`, `0b1110`), replacing `Lt`'s `==` with `!=` (`0b1110`), and deleting the `All` arm (`mask_all` then answers an option: ill-formed).
//~ OUTCOME value 10011001
//~ EVERY value 10011001
fn main() -> Int {
    let v = simd_with_lane(simd_with_lane(simd_splat<Simd[4] i32>(5i32), 0usize, 1i32), 2usize, 9i32);
    let five = simd_splat<Simd[4] i32>(5i32);
    let lt = mask_bits(simd_lt(v, five));
    let le = mask_bits(simd_le(v, five));
    let some = if mask_all(simd_le(v, five)) { 1 } else { 0 };
    let every = if mask_all(simd_eq(v, v)) { 1 } else { 0 };
    sat<u64, Int>(lt) +% sat<u64, Int>(le) *% 1000 +% some *% 100000 +% every *% 10000000
}
