// CPU features natively (`cpu.rs`, systems.md §18.4): each built-in whose instruction the
// emitter chooses by the instruction set, in an instance given a feature token and in one given
// none: a 64-lane `lookup16` (`vpshufb zmm` with AVX-512BW), a 32-byte saturating multiply-add
// (`vpmaddubsw ymm` with AVX2) and a 16-lane `mask_all` (`ptest` with SSE4.1).
fn shuf(v: Simd[64] u8, t: Simd[16] u8) -> Simd[64] u8 { simd_lookup16(v, t) }
fn shuf_wide[w: Avx512](v: Simd[64] u8, t: Simd[16] u8) -> Simd[64] u8 { simd_lookup16(v, t) }
fn madd(a: Simd[32] u8, b: Simd[32] i8) -> Simd[16] i16 { simd_saturating_madd(a, b) }
fn madd_wide[w: Avx2](a: Simd[32] u8, b: Simd[32] i8) -> Simd[16] i16 { simd_saturating_madd(a, b) }
fn same(a: Simd[16] u8, b: Simd[16] u8) -> Bool { mask_all(simd_eq(a, b)) }
fn same_wide[w: Sse42](a: Simd[16] u8, b: Simd[16] u8) -> Bool { mask_all(simd_eq(a, b)) }
fn main[cpu: Cpu]() -> Int {
    let t = simd_splat<Simd[16] u8>(3u8);
    let v = shuf(simd_splat<Simd[64] u8>(1u8), t);
    let m = madd(simd_splat<Simd[32] u8>(2u8), simd_splat<Simd[32] i8>(5i8));
    let s = same(t, t);
    let x = if cpu.avx512() {
        with w = HasAvx512[cpu]() { simd_lane(shuf_wide[w](v, t), 0usize) }
    } else {
        3u8
    };
    let y = if cpu.avx2() {
        with w = HasAvx2[cpu]() { simd_lane(madd_wide[w](simd_splat<Simd[32] u8>(2u8), simd_splat<Simd[32] i8>(1i8)), 0usize) }
    } else {
        simd_lane(m, 0usize)
    };
    let z = if cpu.sse42() { with w = HasSse42[cpu]() { same_wide[w](t, t) } } else { s };
    from<u8, Int>(x) +% from<i16, Int>(y) +% if z { 1 } else { 0 }
}
