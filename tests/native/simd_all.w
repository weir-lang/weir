// `mask_all` of a compare whose `mask_bits` a cold path also reads (`simd.rs`, decision 7516): a
// validator's step, 99 when every byte is zero, else byte `k` of a table `t` for the first lane
// `k` that is not (a load -O2 cannot hoist above the test, so the step branches), at 16, 32 and
// 64 lanes, over bytes a `coin()` chooses, which -O2 cannot fold.
fn mix(acc: Int, v: Int) -> Int { acc *% 31 +% v }

// Byte `k` of `t`, `k` the lowest clear bit of `ok`.
fn at(t: &Slice u8, ok: u64) -> Int {
    match byte_get(t, wrap<u64, usize>(trailing_zeros(bit_not(ok)))) { Some(x) => from<u8, Int>(x), None => 98 }
}
fn first16(v: Simd[16] u8, t: &Slice u8) -> Int {
    let ok = simd_eq(v, simd_splat<Simd[16] u8>(0u8));
    if mask_all(ok) { 99 } else { at(t, mask_bits(ok)) }
}
fn first32(v: Simd[32] u8, t: &Slice u8) -> Int {
    let ok = simd_eq(v, simd_splat<Simd[32] u8>(0u8));
    if mask_all(ok) { 99 } else { at(t, mask_bits(ok)) }
}
fn first64(v: Simd[64] u8, t: &Slice u8) -> Int {
    let ok = simd_eq(v, simd_splat<Simd[64] u8>(0u8));
    if mask_all(ok) { 99 } else { at(t, mask_bits(ok)) }
}
// A mask of wider lanes, and one that crosses a call.
fn wide(v: Simd[8] i32, w: Simd[8] i32) -> Bool { mask_all(simd_le(v, w)) }
fn held(m: Mask[4] f64) -> Bool { mask_all(m) }

fn main() -> Int {
    let s = if coin() { 0u8 } else { 3u8 };
    let t: Array[64] u8 = array_repeat(0u8, 64);
    let k = 0usize;
    loop { if k < 64usize { byte_put(array_view_mut(&mut t), k, wrap<usize, u8>(k *% 7usize +% 1usize)); k = k +% 1usize } else { break } };
    let z = simd_splat<Simd[64] u8>(0u8);
    let acc = mix(0, first64(z, array_view(&t)));
    let acc = mix(acc, first64(simd_with_lane(z, 37usize, s), array_view(&t)));
    let acc = mix(acc, first32(simd_splat<Simd[32] u8>(s), array_view(&t)));
    let acc = mix(acc, first32(simd_with_lane(simd_splat<Simd[32] u8>(0u8), 20usize, 1u8), array_view(&t)));
    let acc = mix(acc, first16(simd_with_lane(simd_splat<Simd[16] u8>(0u8), 15usize, s), array_view(&t)));
    let v = simd_splat<Simd[8] i32>(from<u8, i32>(s));
    let acc = mix(acc, if wide(v, simd_splat<Simd[8] i32>(1i32)) { 1 } else { 2 });
    let f = simd_splat<Simd[4] f64>(1.5);
    mix(acc, if held(simd_le(f, simd_with_lane(f, 2usize, from<u8, f64>(s)))) { 1 } else { 2 })
}
