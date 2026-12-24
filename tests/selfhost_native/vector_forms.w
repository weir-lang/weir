// Vectors across functions compiled with different CPU features, one of which suspends between; and
// a checked `add` of one to eight bytes, whose carry LLVM 23 misreads at -O0 when asked for it.
effect Y { once op y(n: Int) -> Int; }
handler H[al: Alloc](k: Int) for Y {
    once y(n: Int) cont c { let r = resume c(n *% self.k); r }
}
fn pick[a: Avx2](v: Simd[8] i32, m: Mask[8] i32) -> Simd[8] i32 { simd_select(m, v +% v, v) }
fn moved[a: Avx2, y: Y](v: Simd[8] i32, n: Int) -> Simd[8] i32 {
    let m = simd_lt(v, simd_splat<Simd[8] i32>(wrap<Int, i32>(n)));
    let q = y.y(n);
    pick[a](v, m) +% simd_splat<Simd[8] i32>(wrap<Int, i32>(q))
}
fn wide[a: Avx2](v: Simd[64] u8, t: Simd[16] u8) -> Simd[64] u8 {
    bit_xor(simd_lookup16(v, t), simd_lookup16(v, v))
}
fn featured[c: Cpu, al: Alloc]() -> Int {
    let v = simd_from_array([1i32, 2i32, 3i32, 4i32, 5i32, 6i32, 7i32, 8i32]);
    if c.avx2() {
        with a = HasAvx2[c]() {
            with h = H[al](3) {
                let s = moved[a, h](moved[a, h](v, 4), 6);
                let t = simd_from_array([9u8, 8u8, 1u8, 200u8, 4u8, 7u8, 77u8, 1u8, 0u8, 3u8, 2u8, 6u8, 250u8, 8u8, 9u8, 13u8]);
                let u = wide[a](simd_with_lane(simd_splat<Simd[64] u8>(19u8), 40usize, 6u8), t);
                from<i32, Int>(simd_reduce_add(s)) +% from<u8, Int>(simd_reduce_max(u))
            }
        }
    } else {
        493
    }
}
handler Caught for Panic { raise panic(m: Str) { event(m); 0 } }
fn total(v: Simd[8] u8) -> Int { from<u8, Int>(simd_reduce_add(v)) }
fn stepped(v: Simd[8] u8) -> Int {
    with p = Caught { total(add[p](v, simd_splat<Simd[8] u8>(1u8))) }
}
fn main[c: Cpu, al: Alloc]() -> Int {
    let v = simd_from_array([127u8, 254u8, 9u8, 0u8, 9u8, 0u8, 85u8, 1u8]);
    let f = simd_from_array([1.5f32, 3.0f32, fneg(2.0f32), 0.25f32]);
    let back = match try_from<Simd[4] f32, Simd[4] i16>(f) { Some(_) => 1, None => 0 };
    let s = sat<f32, Int>(simd_reduce_add(fmul_add(f, f, f)));
    featured[c, al]() *% 10000 +% stepped(v) *% 10 +% stepped(simd_with_lane(v, 3usize, 255u8)) +% s +% back
}
