// CPU features natively (`cpu.rs`, systems.md §18.4): vectors of 64 and 32 bytes passed by value
// and returned across instances compiled with different features, which LLVM would pass in
// different registers (`ymm` with AVX, two `xmm` without): `wide` (AVX2) calls the baseline
// `bump`, and the closure `f` (compiled without the feature) calls `wide`, from a value `coin()`
// chooses so -O2 cannot fold it.
fn bump(v: Simd[8] u64, b: Simd[32] u8) -> Simd[8] u64 {
    v +% simd_splat<Simd[8] u64>(from<u8, u64>(simd_lane(b, 3usize)))
}
fn wide[t: Avx2](v: Simd[8] u64, b: Simd[32] u8) -> Simd[8] u64 {
    let w = bump(v, b);
    simd_select(simd_gt(w, v), w, v) +% v
}
fn bytes(s: u8) -> Simd[32] u8 { simd_with_lane(simd_splat<Simd[32] u8>(s), 3usize, s +% 7u8) }
fn words(s: u64) -> Simd[8] u64 { simd_with_lane(simd_splat<Simd[8] u64>(s), 5usize, s *% 3u64) }
fn sum(v: Simd[8] u64) -> Int { sat<u64, Int>(simd_reduce_add(v)) }
fn main[cpu: Cpu]() -> Int {
    let s = if coin() { 200u8 } else { 9u8 };
    let v = words(from<u8, u64>(s));
    let b = bytes(s);
    if cpu.avx2() {
        with t = HasAvx2[cpu]() {
            let f = |x: Simd[8] u64| -> Simd[8] u64 { wide[t](x, b) };
            sum(wide[t](v, b)) *% 1000 +% sum(f(v +% v))
        }
    } else {
        0
    }
}
