// corpus.md §5.Z.1 A-bytes-load-vector ✅ R-Bytes: a word built-in at a vector type `Simd[n] T` reads or writes `n` lanes of `size(T)` bytes in a row, each in the window's byte order: `load_le`/`load_be` at `u8`, `u32`, `u64` and `f32` lanes (a float lane from its bits) equal the scalar windows lane by lane, `store_be`/`store_le` of a vector write what the scalar loads read back, and `str_load_le` reads a `Str` (decision 7410)
// The bytes are 1..16 in a `Array[16] u8`. Every one of the 16 checks holds, in the interpreter and natively (one `align 1` vector load or store, through `llvm.bswap` on the vector for the big-endian forms on a little-endian host).
//~ OUTCOME value 16
fn one(ok: Bool) -> Int {
    if ok { 1 } else { 0 }
}

fn main[p: Panic]() -> Int {
    let b: Array[16] u8 = array_repeat(0u8, 16);
    let k = 0usize;
    loop {
        if k < 16usize { byte_set[p](array_view_mut(&mut b), k, wrap<usize, u8>(k +% 1usize)); k = k +% 1usize } else { break }
    };
    let v8 = load_le<Simd[16] u8>(array_view(&b), 0);
    let w8 = load_be<Simd[16] u8>(array_view(&b), 0);
    let l32 = load_le<Simd[4] u32>(array_view(&b), 0);
    let b32 = load_be<Simd[2] u32>(array_view(&b), 8);
    let l64 = load_le<Simd[2] u64>(array_view(&b), 0);
    let b64 = load_be<Simd[2] u64>(array_view(&b), 0);
    let f = load_le<Simd[4] f32>(array_view(&b), 0);
    let g = load_be<Simd[2] f32>(array_view(&b), 3);
    let c: Array[16] u8 = array_repeat(0u8, 16);
    store_be(array_view_mut(&mut c), 0, l32);
    let e: Array[16] u8 = array_repeat(0u8, 16);
    store_le<Simd[2] u64>(array_view_mut(&mut e), 0, b64);
    let d: Array[8] u8 = array_repeat(0u8, 8);
    store_be(array_view_mut(&mut d), 0, g);
    let s = str_load_le<Simd[4] u16>[p]("ABCDEFGH", 0);
    one(simd_lane(v8, 0usize) == 1u8)
        +% one(simd_lane(v8, 15usize) == 16u8)
        +% one(simd_lane(w8, 9usize) == load_be<u8>(array_view(&b), 9))
        +% one(simd_lane(l32, 1usize) == load_le<u32>(array_view(&b), 4))
        +% one(simd_lane(l32, 3usize) == load_le<u32>(array_view(&b), 12))
        +% one(simd_lane(b32, 0usize) == load_be<u32>(array_view(&b), 8))
        +% one(simd_lane(b32, 1usize) == load_be<u32>(array_view(&b), 12))
        +% one(simd_lane(l64, 1usize) == load_le<u64>(array_view(&b), 8))
        +% one(simd_lane(b64, 0usize) == load_be<u64>(array_view(&b), 0))
        +% one(fto_bits(simd_lane(f, 2usize)) == load_le<u32>(array_view(&b), 8))
        +% one(fto_bits(simd_lane(g, 1usize)) == load_be<u32>(array_view(&b), 7))
        +% one(load_le<u64>(array_view(&e), 8) == load_be<u64>(array_view(&b), 8))
        +% one(load_be<u32>(array_view(&c), 4) == load_le<u32>(array_view(&b), 4))
        +% one(load_be<u32>(array_view(&d), 4) == load_be<u32>(array_view(&b), 7))
        +% one(simd_lane(s, 3usize) == str_load_le<u16>[p]("ABCDEFGH", 6))
        +% one(mask_all(simd_eq(load_le<Simd[16] u8>(array_view(&c), 0), load_be<Simd[16] u8>(array_view(&c), 0))))
}
