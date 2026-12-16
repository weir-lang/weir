// Vector byte windows natively (`simd.rs`): `load_le`/`load_be` at every lane width (8 to 64
// bits, signed, unsigned and float lanes, 2 to 64 lanes) over a `&Slice u8` view at odd offsets,
// each lane folded into a hash; `store_le`/`store_be` of each read back by the scalar windows;
// a `Str` window; and one `coin()` each for a `[p]` load and store one byte past the end.
fn h(acc: u64, x: u64) -> u64 { bit_xor(acc, x) *% 1099511628211u64 }
fn h8(acc: u64, v: Simd[64] u8) -> u64 {
    let k = 0usize; let a = acc;
    loop { if k < 64usize { a = h(a, from<u8, u64>(simd_lane(v, k))); k = k +% 1usize } else { break } };
    a
}
fn h16(acc: u64, v: Simd[8] i16) -> u64 {
    let k = 0usize; let a = acc;
    loop { if k < 8usize { a = h(a, wrap<i16, u64>(simd_lane(v, k))); k = k +% 1usize } else { break } };
    a
}
fn h32(acc: u64, v: Simd[4] u32) -> u64 {
    let k = 0usize; let a = acc;
    loop { if k < 4usize { a = h(a, from<u32, u64>(simd_lane(v, k))); k = k +% 1usize } else { break } };
    a
}
fn h64(acc: u64, v: Simd[2] u64) -> u64 {
    h(h(acc, simd_lane(v, 0usize)), simd_lane(v, 1usize))
}
fn hf(acc: u64, v: Simd[4] f32, w: Simd[2] f64) -> u64 {
    let k = 0usize; let a = acc;
    loop { if k < 4usize { a = h(a, from<u32, u64>(fto_bits(simd_lane(v, k)))); k = k +% 1usize } else { break } };
    h(h(a, fto_bits(simd_lane(w, 0usize))), fto_bits(simd_lane(w, 1usize)))
}
fn reads(b: &Slice u8) -> u64 {
    if 80usize <= bytes_len(b) {
        let a = h8(0u64, load_le<Simd[64] u8>(b, 3));
        let a = h8(a, load_be<Simd[64] u8>(b, 1));
        let a = h16(a, load_le<Simd[8] i16>(b, 5));
        let a = h16(a, load_be<Simd[8] i16>(b, 7));
        let a = h32(a, load_le<Simd[4] u32>(b, 9));
        let a = h32(a, load_be<Simd[4] u32>(b, 11));
        let a = h64(a, load_le<Simd[2] u64>(b, 13));
        let a = h64(a, load_be<Simd[2] u64>(b, 15));
        let a = hf(a, load_le<Simd[4] f32>(b, 17), load_be<Simd[2] f64>(b, 19));
        let a = hf(a, load_be<Simd[4] f32>(b, 21), load_le<Simd[2] f64>(b, 23));
        let w = load_le<Simd[32] u8>(b, 33);
        h(a, from<u8, u64>(simd_lane(w, 31usize)))
    } else { 0u64 }
}
fn writes(acc: u64) -> u64 {
    let c: Array[64] u8 = array_repeat(0u8, 64);
    store_le(array_view_mut(&mut c), 1, simd_splat<Simd[8] u16>(258u16));
    store_be(array_view_mut(&mut c), 17, simd_with_lane(simd_splat<Simd[4] u32>(16909060u32), 2usize, 7u32));
    store_le(array_view_mut(&mut c), 33, simd_splat<Simd[2] u64>(72623859790382856u64));
    store_be(array_view_mut(&mut c), 48, simd_splat<Simd[2] f32>(fneg(1.5f32)));
    store_le(array_view_mut(&mut c), 56, simd_splat<Simd[1] f64>(0.1));
    let a = h(acc, from<u16, u64>(load_be<u16>(array_view(&c), 3)));
    let a = h(a, from<u32, u64>(load_le<u32>(array_view(&c), 25)));
    let a = h(a, load_be<u64>(array_view(&c), 41));
    let a = h(a, from<u32, u64>(load_le<u32>(array_view(&c), 49)));
    h(a, load_le<u64>(array_view(&c), 56))
}
fn main[p: Panic]() -> u64 {
    let b: Array[80] u8 = array_repeat(0u8, 80);
    let k = 0usize;
    loop {
        if k < 80usize { byte_set[p](array_view_mut(&mut b), k, wrap<usize, u8>(k *% 37usize +% 11usize)); k = k +% 1usize } else { break }
    };
    let a = writes(reads(array_view(&b)));
    let s = str_load_be<Simd[2] u32>[p]("ABCDEFGHI", 1);
    let a = h(a, from<u32, u64>(simd_lane(s, 1usize)));
    let at = if coin() { 65usize } else { 64usize };
    let x = load_be<Simd[4] u32>[p](array_view(&b), at);
    let a = h(a, from<u32, u64>(simd_lane(x, 3usize)));
    let to = if coin() { 49usize } else { 48usize };
    store_le[p](array_view_mut(&mut b), to, simd_splat<Simd[16] u16>(3u16));
    h(a, from<u8, u64>(byte_at[p](array_view(&b), 79)))
}
