// corpus.md §5.W.24 A-bits-carryless-mul ✅ W-Type: `carryless_mul(a, b)` is the low half of the carry-less (GF(2)) product of two unsigned integers of one width, at `u8`, `u16`, `u32`, `u64` and `usize` and lane by lane on `Simd[16] u8` and `Simd[4] u32`; with `b` all ones it is the prefix XOR of `a` (decision 7421)
// Each product equals the shift-and-XOR loop's below at 64 bits, truncated to the width (the low bits of a carry-less product depend only on the operands' low bits); `carryless_mul(m, u64::MAX)` equals the six-step prefix XOR. Every one of the 12 checks holds, in the interpreter and natively (`@llvm.clmul`).
//~ OUTCOME value 12
//~ EVERY value 12
fn one(ok: Bool) -> Int { if ok { 1 } else { 0 } }

// The carry-less product by the bit loop: `a` shifted to each set bit of `b`, XORed.
fn clmul[p: Panic](a: u64, b: u64) -> u64 {
    let x = a;
    let y = b;
    let r = 0u64;
    loop {
        if y == 0u64 { break } else {
            if bit_and(y, 1u64) == 1u64 { r = bit_xor(r, x) } else { };
            x = x *% 2u64;
            y = shr[p](y, 1u64)
        }
    };
    r
}

// Bit `k` the XOR of bits `0..=k`, as simdjson's inside-quotes mask before `pclmulqdq`.
fn prefix_xor[p: Panic](m: u64) -> u64 {
    let x = bit_xor(m, shl[p](m, 1u64));
    let x = bit_xor(x, shl[p](x, 2u64));
    let x = bit_xor(x, shl[p](x, 4u64));
    let x = bit_xor(x, shl[p](x, 8u64));
    let x = bit_xor(x, shl[p](x, 16u64));
    bit_xor(x, shl[p](x, 32u64))
}

fn main[p: Panic]() -> Int {
    let max = 18446744073709551615u64;
    let a = 12297829382473034410u64;
    let b = 1311768467463790320u64;
    let quotes = 9223372036854775825u64;
    let v = simd_with_lane(simd_splat<Simd[16] u8>(201u8), 3usize, 255u8);
    let w = simd_with_lane(simd_splat<Simd[4] u32>(4294967295u32), 2usize, 65537u32);
    one(carryless_mul(a, b) == clmul[p](a, b))
        +% one(carryless_mul(max, max) == clmul[p](max, max))
        +% one(carryless_mul(b, 0u64) == 0u64)
        +% one(carryless_mul(quotes, max) == prefix_xor[p](quotes))
        +% one(carryless_mul(b, max) == prefix_xor[p](b))
        +% one(carryless_mul(200u8, 77u8) == wrap<u64, u8>(clmul[p](200u64, 77u64)))
        +% one(carryless_mul(65535u16, 43981u16) == wrap<u64, u16>(clmul[p](65535u64, 43981u64)))
        +% one(carryless_mul(4294967295u32, 2863311530u32) == wrap<u64, u32>(clmul[p](4294967295u64, 2863311530u64)))
        +% one(carryless_mul(wrap<u64, usize>(a), 3usize) == wrap<u64, usize>(clmul[p](a, 3u64)))
        +% one(simd_lane(carryless_mul(v, simd_splat<Simd[16] u8>(7u8)), 0usize) == wrap<u64, u8>(clmul[p](201u64, 7u64)))
        +% one(simd_lane(carryless_mul(v, simd_splat<Simd[16] u8>(7u8)), 3usize) == wrap<u64, u8>(clmul[p](255u64, 7u64)))
        +% one(simd_reduce_xor(carryless_mul(w, w)) == wrap<u64, u32>(bit_xor(bit_xor(clmul[p](4294967295u64, 4294967295u64), clmul[p](4294967295u64, 4294967295u64)), bit_xor(clmul[p](65537u64, 65537u64), clmul[p](4294967295u64, 4294967295u64)))))
}
