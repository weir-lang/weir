// corpus.md §5.W.22 R-simd-madd-lanes ❌ W-Type: `simd_madd(a, b)` takes two `Simd[2n] i16` and `simd_saturating_madd(a, b)` a `Simd[2n] u8` and a `Simd[2n] i8`, `2n >= 2`: a `u16` or `i8` first operand, a `u16` or `u8` second one, a 1-lane operand and operands of 16 and 8 lanes are W-Type, at the operand found wrong (decision 7515)
//~ ERROR W-Type @13
//~ ERROR W-Type @18
//~ ERROR W-Type @20
//~ ERROR W-Type @23
//~ ERROR W-Type @26
//~ ERROR W-Type @31
//~ ERROR W-Type @35
fn main() -> Int {
    let w = simd_splat<Simd[16] i16>(1i16);
    let x = simd_splat<Simd[32] u8>(1u8);
    let a = simd_madd(
        simd_splat<Simd[16] u16>(1u16),
        w
    );
    let b = simd_madd(
        w,
        simd_splat<Simd[16] u16>(1u16)
    );
    let c = simd_madd(simd_splat<Simd[1] i16>(1i16), simd_splat<Simd[1] i16>(1i16));
    let d = simd_madd(
        w,
        simd_splat<Simd[8] i16>(1i16)
    );
    let e = simd_saturating_madd(
        simd_splat<Simd[32] i8>(1i8),
        simd_splat<Simd[32] i8>(1i8)
    );
    let f = simd_saturating_madd(
        x,
        x
    );
    let g = simd_saturating_madd(
        x,
        simd_splat<Simd[16] i8>(1i8)
    );
    0
}
