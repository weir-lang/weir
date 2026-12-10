// A byte codec's reinterpretations natively (`simd.rs`, decisions 7480, 7481): `simd_bitcast`
// between lane types of one size, a lookup in a table per 16 lanes at 16, 32 and 64 lanes, a
// constant permutation of each half of a data vector, and base64's multiply-adds written over
// the wider lanes, over values a `coin()` chooses, which -O2 cannot fold.
fn mix(acc: Int, v: Int) -> Int { acc *% 31 +% v }

fn words(v: Simd[32] u8) -> Simd[16] u16 { simd_bitcast<Simd[16] u16>(v) }
fn floats(v: Simd[16] u16) -> Simd[4] f64 { simd_bitcast<Simd[4] f64>(v) }
fn ints(v: Simd[4] f64) -> Simd[8] i32 { simd_bitcast<Simd[8] i32>(v) }
fn chunk16(v: Simd[16] u8, t: Simd[16] u8) -> Simd[16] u8 { simd_lookup16(v, t) }
fn chunk32(v: Simd[32] u8, t: Simd[32] u8) -> Simd[32] u8 { simd_lookup16(v, t) }
fn chunk64(v: Simd[64] u8, t: Simd[64] u8) -> Simd[64] u8 { simd_lookup16(v, t) }
// Each half of `v` permuted by constant indices: lanes 2, 1, 0 of each group of three bytes
// moved to the front, base64's packing shuffle; indices past 15 read their half's own lanes.
fn pack(v: Simd[32] u8) -> Simd[32] u8 {
    let idx = simd_from_array([2u8, 1u8, 0u8, 6u8, 5u8, 4u8, 10u8, 9u8, 8u8, 14u8, 13u8, 12u8, 255u8, 255u8, 255u8, 255u8, 18u8, 17u8, 16u8, 22u8, 21u8, 20u8, 26u8, 25u8, 24u8, 30u8, 29u8, 28u8, 31u8, 31u8, 31u8, 31u8]);
    simd_lookup16(idx, v)
}
// Adjacent 6-bit values joined, as `pmaddubsw` with 0x40 and 1 would: `lo * 64 + hi`.
fn madd_bytes(v: Simd[32] u8) -> Simd[16] u16 {
    let w = simd_bitcast<Simd[16] u16>(v);
    let lo = bit_and(w, simd_splat<Simd[16] u16>(255u16));
    let hi = shr_proved(w, 8u16);
    lo *% simd_splat<Simd[16] u16>(64u16) +% hi
}
// Adjacent 12-bit values joined, as `pmaddwd` with 0x1000 and 1 would: `lo * 4096 + hi`.
fn madd_words(v: Simd[16] u16) -> Simd[8] u32 {
    let w = simd_bitcast<Simd[8] u32>(v);
    let lo = bit_and(w, simd_splat<Simd[8] u32>(65535u32));
    let hi = shr_proved(w, 16u32);
    lo *% simd_splat<Simd[8] u32>(4096u32) +% hi
}

fn bytes16(s: u8) -> Simd[16] u8 {
    let v = simd_splat<Simd[16] u8>(0u8);
    let k = 0usize;
    loop { if k < 16usize { v = simd_with_lane(v, k, wrap<usize, u8>(k *% 37usize) +% s); k = k +% 1usize } else { break } };
    v
}
fn bytes32(s: u8) -> Simd[32] u8 {
    let v = simd_splat<Simd[32] u8>(0u8);
    let k = 0usize;
    loop { if k < 32usize { v = simd_with_lane(v, k, wrap<usize, u8>(k *% 37usize) +% s); k = k +% 1usize } else { break } };
    v
}
fn bytes64(s: u8) -> Simd[64] u8 {
    let v = simd_splat<Simd[64] u8>(0u8);
    let k = 0usize;
    loop { if k < 64usize { v = simd_with_lane(v, k, wrap<usize, u8>(k *% 37usize) +% s); k = k +% 1usize } else { break } };
    v
}
fn sum(v: Simd[32] u8) -> Int { from<u32, Int>(simd_reduce_add(simd_bitcast<Simd[8] u32>(v))) }

fn main() -> Int {
    let s = if coin() { 100u8 } else { 249u8 };
    let r = s *% 5u8 +% 1u8;
    let w = words(bytes32(s));
    let acc = mix(0, from<u16, Int>(simd_reduce_xor(w)));
    let f = floats(w);
    let acc = mix(acc, wrap<u64, Int>(fto_bits(simd_lane(f, 3usize))));
    let acc = mix(acc, from<i32, Int>(simd_reduce_add(ints(f))));
    let acc = mix(acc, from<u8, Int>(simd_reduce_add(chunk16(bytes16(s), bytes16(r)))));
    let acc = mix(acc, sum(chunk32(bytes32(s), bytes32(r))));
    let c = simd_bitcast<Simd[8] u64>(chunk64(bytes64(s), bytes64(r)));
    let acc = mix(acc, wrap<u64, Int>(simd_reduce_xor(c)));
    let acc = mix(acc, sum(pack(bytes32(r))));
    let acc = mix(acc, from<u16, Int>(simd_reduce_xor(madd_bytes(bytes32(s)))));
    mix(acc, from<u32, Int>(simd_reduce_xor(madd_words(words(bytes32(r))))))
}
