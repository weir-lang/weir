// corpus.md §5.W.22 R-simd-bitcast-size ❌ W-Type: `simd_bitcast<W>(v)` takes a `Simd` operand and a `Simd` type argument of the same total size: 32 bytes to a 16-byte `Simd[8] u16`, 16 bytes of `f32` lanes to 32 of `f64`, a `Mask` operand, a `Mask` type argument and a scalar operand are W-Type (decision 7480)
//~ ERROR W-Type @10
//~ ERROR W-Type @11
//~ ERROR W-Type @12
//~ ERROR W-Type @13
//~ ERROR W-Type @14
fn main() -> Int {
    let v = simd_splat<Simd[32] u8>(1u8);
    let f = simd_splat<Simd[4] f32>(1.0f32);
    let a = simd_bitcast<Simd[8] u16>(v);
    let b = simd_bitcast<Simd[4] f64>(f);
    let c = simd_bitcast<Simd[32] u8>(simd_eq(v, v));
    let d = simd_bitcast<Mask[32] u8>(v);
    let e = simd_bitcast<Simd[4] u8>(7u32);
    0
}
