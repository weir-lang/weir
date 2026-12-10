// The codec built-ins natively (`simd.rs`, systems.md §18.7): `simd_lookup16` at 16, 32 and 64
// lanes, `carryless_mul` at every unsigned width and lane by lane at 8- to 64-bit lanes,
// `simd_from_array` and `simd_to_array`, over values a `coin()` chooses, which -O2 cannot fold.
fn mix(acc: Int, v: Int) -> Int { acc *% 31 +% v }

fn look16(v: Simd[16] u8, t: Simd[16] u8) -> Simd[16] u8 { simd_lookup16(v, t) }
fn look32(v: Simd[32] u8, t: Simd[16] u8) -> Simd[32] u8 { simd_lookup16(v, t) }
fn look64(v: Simd[64] u8, t: Simd[16] u8) -> Simd[64] u8 { simd_lookup16(v, t) }
// simdjson's low-nibble table: a literal, which -O2 folds to a constant vector.
fn lo_table() -> Simd[16] u8 {
    simd_from_array([16u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 8u8, 12u8, 1u8, 2u8, 9u8, 0u8, 0u8])
}
fn prefix_xor(m: u64) -> u64 { carryless_mul(m, 18446744073709551615u64) }

fn lookups(s: u8) -> Int {
    let t = simd_from_array([s, 1u8, 2u8, 255u8, 4u8, 5u8, 128u8, 7u8, 8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 99u8]);
    let v = simd_splat<Simd[64] u8>(0u8);
    let k = 0usize;
    loop {
        if k < 64usize {
            v = simd_with_lane(v, k, wrap<usize, u8>(k *% 37usize) +% s);
            k = k +% 1usize
        } else { break }
    };
    let a = simd_to_array(look64(v, t));
    let acc = 0;
    let k = 0usize;
    loop {
        if k < 64usize { acc = mix(acc, from<u8, Int>(array_get(&a, k))); k = k +% 1usize } else { break }
    };
    let w = simd_splat<Simd[32] u8>(s *% 3u8);
    let w = simd_with_lane(w, 7usize, 255u8);
    let acc = mix(acc, from<u8, Int>(simd_reduce_xor(look32(w, lo_table()))));
    let x = simd_with_lane(simd_splat<Simd[16] u8>(s), 2usize, 17u8);
    mix(acc, from<u8, Int>(simd_reduce_add(look16(x, t))))
}

fn clmuls(s: u64) -> Int {
    let m = s *% 11400714819323198485u64;
    let acc = mix(0, wrap<u64, Int>(prefix_xor(m)));
    let acc = mix(acc, wrap<u64, Int>(carryless_mul(m, s)));
    let acc = mix(acc, from<u8, Int>(carryless_mul(wrap<u64, u8>(m), wrap<u64, u8>(s))));
    let acc = mix(acc, from<u16, Int>(carryless_mul(wrap<u64, u16>(m), 65535u16)));
    let acc = mix(acc, from<u32, Int>(carryless_mul(wrap<u64, u32>(m), wrap<u64, u32>(s))));
    let acc = mix(acc, wrap<usize, Int>(carryless_mul(wrap<u64, usize>(m), 3usize)));
    let b = simd_with_lane(simd_splat<Simd[16] u8>(wrap<u64, u8>(m)), 5usize, 255u8);
    let acc = mix(acc, from<u8, Int>(simd_reduce_xor(carryless_mul(b, simd_splat<Simd[16] u8>(wrap<u64, u8>(s))))));
    let h = simd_with_lane(simd_splat<Simd[8] u16>(wrap<u64, u16>(m)), 1usize, 65535u16);
    let acc = mix(acc, from<u16, Int>(simd_reduce_add(carryless_mul(h, h))));
    let w = simd_with_lane(simd_splat<Simd[4] u32>(wrap<u64, u32>(m)), 3usize, wrap<u64, u32>(s));
    let acc = mix(acc, from<u32, Int>(simd_reduce_or(carryless_mul(w, simd_splat<Simd[4] u32>(4294967295u32)))));
    let d = simd_with_lane(simd_splat<Simd[8] u64>(m), 6usize, s);
    let e = simd_to_array(carryless_mul(d, simd_splat<Simd[8] u64>(18446744073709551615u64)));
    let acc = mix(acc, wrap<u64, Int>(array_get(&e, 0usize)));
    mix(acc, wrap<u64, Int>(array_get(&e, 6usize)))
}

fn arrays(s: Int) -> Int {
    let f = simd_from_array([1.5f32, nearest<i32, f32>(sat<Int, i32>(s)), 0.25f32, fneg(8.0f32)]);
    let g = simd_to_array(fmul(f, f));
    let i = simd_from_array([wrap<Int, i64>(s), wrap<Int, i64>(0 -% s), 7i64, 9i64]);
    let j = simd_to_array(simd_reverse(i));
    let acc = mix(0, sat<f32, Int>(array_get(&g, 1usize)));
    let acc = mix(acc, sat<f32, Int>(array_get(&g, 3usize)));
    mix(acc, from<i64, Int>(array_get(&j, 0usize) +% array_get(&j, 2usize)))
}

fn main() -> Int {
    let s = if coin() { 100 } else { 0 -% 7 };
    let acc = mix(lookups(wrap<Int, u8>(s)), clmuls(wrap<Int, u64>(s)));
    mix(acc, arrays(s))
}
