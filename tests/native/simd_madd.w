// The pairwise widening multiply-adds natively (`simd.rs`, decision 7515): `simd_madd` of `i16`
// lanes into `i32` at 2, 8, 16 and 32 lanes, and `simd_saturating_madd` of `u8` lanes by `i8` ones
// into `i16` at 8, 16, 32 and 64 lanes, each also by base64's constant multipliers (`wordsk`,
// `bytesk`), over bytes a `coin()` chooses, which -O2 cannot fold. Bytes 0 to 3 of the `i16`
// operands are two -32768s, the one pair whose sum wraps; bytes 0 to 3 of the byte operands are
// 255 by 127 and 255 by -128, sums past `i16`'s bounds either way.
fn mix(acc: Int, v: Int) -> Int { acc *% 31 +% v }

fn words2(a: Simd[2] i16, b: Simd[2] i16) -> Simd[1] i32 { simd_madd(a, b) }
fn words8(a: Simd[8] i16, b: Simd[8] i16) -> Simd[4] i32 { simd_madd(a, b) }
fn words16(a: Simd[16] i16, b: Simd[16] i16) -> Simd[8] i32 { simd_madd(a, b) }
fn words32(a: Simd[32] i16, b: Simd[32] i16) -> Simd[16] i32 { simd_madd(a, b) }
fn bytes8(a: Simd[8] u8, b: Simd[8] i8) -> Simd[4] i16 { simd_saturating_madd(a, b) }
fn bytes16(a: Simd[16] u8, b: Simd[16] i8) -> Simd[8] i16 { simd_saturating_madd(a, b) }
fn bytes32(a: Simd[32] u8, b: Simd[32] i8) -> Simd[16] i16 { simd_saturating_madd(a, b) }
fn bytes64(a: Simd[64] u8, b: Simd[64] i8) -> Simd[32] i16 { simd_saturating_madd(a, b) }
// The first of each pair by 4096 and the second by 1; by 64 and by 1.
fn wordsk(a: Simd[16] i16) -> Simd[8] i32 { simd_madd(a, simd_bitcast<Simd[16] i16>(simd_splat<Simd[8] u32>(69632u32))) }
fn bytesk(a: Simd[32] u8) -> Simd[16] i16 { simd_saturating_madd(a, simd_bitcast<Simd[32] i8>(simd_splat<Simd[16] u16>(320u16))) }

// 64 bytes, byte `k` `k * m + s` (wrapping), bytes 0 to 3 then `head`'s.
fn fill(s: u8, m: usize, head: Simd[4] u8) -> Array[64] u8 {
    let b: Array[64] u8 = array_repeat(0u8, 64);
    let k = 0usize;
    loop { if k < 64usize { byte_put(array_view_mut(&mut b), k, wrap<usize, u8>(k *% m) +% s); k = k +% 1usize } else { break } };
    store_le(array_view_mut(&mut b), 0, head);
    b
}
fn words(acc: Int, a: &Array[64] u8, b: &Array[64] u8) -> Int {
    let acc = mix(acc, from<i32, Int>(simd_lane(words2(load_le<Simd[2] i16>(array_view(a), 0), load_le<Simd[2] i16>(array_view(b), 0)), 0usize)));
    let acc = mix(acc, from<i32, Int>(simd_reduce_xor(words8(load_le<Simd[8] i16>(array_view(a), 0), load_le<Simd[8] i16>(array_view(b), 0)))));
    let acc = mix(acc, from<i32, Int>(simd_reduce_xor(words16(load_le<Simd[16] i16>(array_view(a), 0), load_le<Simd[16] i16>(array_view(b), 0)))));
    let acc = mix(acc, from<i32, Int>(simd_reduce_xor(wordsk(load_le<Simd[16] i16>(array_view(a), 32)))));
    let w = words32(load_le<Simd[32] i16>(array_view(a), 0), load_le<Simd[32] i16>(array_view(b), 0));
    mix(mix(acc, from<i32, Int>(simd_reduce_xor(w))), from<i32, Int>(simd_lane(w, 15usize)))
}
fn bytes(acc: Int, a: &Array[64] u8, b: &Array[64] u8) -> Int {
    let acc = mix(acc, from<i16, Int>(simd_reduce_xor(bytes8(load_le<Simd[8] u8>(array_view(a), 0), load_le<Simd[8] i8>(array_view(b), 0)))));
    let acc = mix(acc, from<i16, Int>(simd_reduce_xor(bytes16(load_le<Simd[16] u8>(array_view(a), 0), load_le<Simd[16] i8>(array_view(b), 0)))));
    let acc = mix(acc, from<i16, Int>(simd_reduce_xor(bytes32(load_le<Simd[32] u8>(array_view(a), 0), load_le<Simd[32] i8>(array_view(b), 0)))));
    let acc = mix(acc, from<i16, Int>(simd_reduce_xor(bytesk(load_le<Simd[32] u8>(array_view(a), 32)))));
    let w = bytes64(load_le<Simd[64] u8>(array_view(a), 0), load_le<Simd[64] i8>(array_view(b), 0));
    let acc = mix(mix(acc, from<i16, Int>(simd_reduce_xor(w))), from<i16, Int>(simd_lane(w, 0usize)));
    mix(mix(acc, from<i16, Int>(simd_lane(w, 1usize))), from<i16, Int>(simd_lane(w, 31usize)))
}

fn main() -> Int {
    let c = coin();
    let s = if c { 100u8 } else { 7u8 };
    let mins = simd_from_array([0u8, 128u8, 0u8, 128u8]);
    let a = fill(s, 37usize, mins);
    let b = fill(s *% 3u8 +% 1u8, 4099usize, mins);
    let acc = words(0, &a, &b);
    let u = fill(s, 37usize, simd_splat<Simd[4] u8>(255u8));
    let i = fill(s +% 9u8, 53usize, simd_from_array([127u8, 127u8, 128u8, 128u8]));
    bytes(acc, &u, &i)
}
