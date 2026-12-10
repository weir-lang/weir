// corpus.md §5.K.194 A-mut-simd-bitwise ✅ `bit_and`, `bit_or`, `bit_xor` and `bit_not` on `Simd[2] i32` are the scalar operations lane by lane: `12 & 10 = 8`, `12 | 10 = 14`, `12 ^ 10 = 6`, `!12 = -13` (decision 3886)
// Kills `simd_lanewise`'s mutants deleting the `BitNot`, `BitAnd`, `BitOr` and `BitXor` arms (an ill-formed run), deleting the `!`, and swapping `&`, `|`, `^` for one another: each changes one digit group of the value.
//~ OUTCOME value -12938592
//~ EVERY value -12938592
fn main() -> Int {
    let a = simd_splat<Simd[2] i32>(12i32);
    let b = simd_splat<Simd[2] i32>(10i32);
    let and = simd_lane(bit_and(a, b), 1usize);
    let or = simd_lane(bit_or(a, b), 1usize);
    let xor = simd_lane(bit_xor(a, b), 1usize);
    let not = simd_lane(bit_not(a), 1usize);
    from<i32, Int>(and) +% from<i32, Int>(or) *% 100 +% from<i32, Int>(xor) *% 10000 +% from<i32, Int>(not) *% 1000000
}
