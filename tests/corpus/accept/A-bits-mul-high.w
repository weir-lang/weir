// corpus.md §5.W.24 A-bits-mul-high ✅ W-Type: `mul_high(a, b)` is the high half of the exact product at twice the width, of the operands' type: unsigned (`u8`, `u64`) a zero-extended product, signed (`i8`, `i64`) a sign-extended one whose high half rounds toward negative infinity, lane by lane on `Simd[4] u32` and `Simd[2] u64` (decision 4330)
// Every one of the 9 checks holds, in the interpreter and natively (`zext`/`sext`, `mul`, `lshr`, `trunc` at twice the width).
//~ OUTCOME value 9
//~ EVERY value 9
fn one(ok: Bool) -> Int {
    if ok { 1 } else { 0 }
}

fn main() -> Int {
    let umax = 18446744073709551615u64;
    let imin = wrap<u64, i64>(9223372036854775808u64);
    let imax = 9223372036854775807i64;
    let neg1 = wrap<u64, i64>(umax);
    let w = simd_splat<Simd[4] u32>(4294967295u32);
    let d = simd_splat<Simd[2] u64>(9223372036854775808u64);
    one(mul_high(umax, umax) == 18446744073709551614u64)
        +% one(mul_high(4294967296u64, 4294967296u64) == 1u64)
        +% one(mul_high(neg1, 1i64) == neg1)
        +% one(mul_high(imin, imin) == 4611686018427387904i64)
        +% one(mul_high(imin, imax) == wrap<u64, i64>(13835058055282163712u64))
        +% one(mul_high(200u8, 200u8) == 156u8)
        +% one(mul_high(wrap<u8, i8>(128u8), 127i8) == wrap<u8, i8>(192u8))
        +% one(simd_reduce_add(mul_high(w, simd_splat<Simd[4] u32>(2u32))) == 4u32)
        +% one(simd_reduce_add(mul_high(d, simd_splat<Simd[2] u64>(4u64))) == 4u64)
}
