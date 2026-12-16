// corpus.md §5.W.22 A-simd-bitcast ✅ W-Type: `simd_bitcast<W>(v)` rereads a `Simd`'s bytes as the `Simd` type `W` of the same total size, lane `k` of `W` the bytes `k · size(U) ..` of `v`'s little-endian image: at each of the twelve lane types against the little-endian byte windows (float lanes by their bits), at 16 and 64 bytes, and through every ordered pair of lane types, the bytes surviving each step (decision 7480)
// The 32 bytes are `37k + 3` modulo 256. Ten integer checks against `load_le`, twelve float lanes against `load_le<u32>`/`load_le<u64>` by `fto_bits`, five lanes against their little-endian values written out, a 16- and a 64-byte check, and a walk of 144 bitcasts that takes every ordered pair of the twelve lane types once (an Euler circuit from `u8` back to `u8`), each step's bytes equal to the source's: 173 in all, in the interpreter and natively (one `bitcast`, no instruction).
//~ OUTCOME value 173
//~ EVERY value 173
fn one(ok: Bool) -> Int { if ok { 1 } else { 0 } }

// Whether `v`'s 32 bytes are the source's.
fn same(v: Simd[32] u8, src: Simd[32] u8) -> Int { one(mask_all(simd_eq(v, src))) }

// Each integer lane type against the byte window at that type.
fn ints(b: &Array[64] u8, src: Simd[32] u8) -> Int {
    one(mask_all(simd_eq(simd_bitcast<Simd[32] u8>(src), load_le<Simd[32] u8>(array_view(b), 0))))
        +% one(mask_all(simd_eq(simd_bitcast<Simd[32] i8>(src), load_le<Simd[32] i8>(array_view(b), 0))))
        +% one(mask_all(simd_eq(simd_bitcast<Simd[16] u16>(src), load_le<Simd[16] u16>(array_view(b), 0))))
        +% one(mask_all(simd_eq(simd_bitcast<Simd[16] i16>(src), load_le<Simd[16] i16>(array_view(b), 0))))
        +% one(mask_all(simd_eq(simd_bitcast<Simd[8] u32>(src), load_le<Simd[8] u32>(array_view(b), 0))))
        +% one(mask_all(simd_eq(simd_bitcast<Simd[8] i32>(src), load_le<Simd[8] i32>(array_view(b), 0))))
        +% one(mask_all(simd_eq(simd_bitcast<Simd[4] u64>(src), load_le<Simd[4] u64>(array_view(b), 0))))
        +% one(mask_all(simd_eq(simd_bitcast<Simd[4] i64>(src), load_le<Simd[4] i64>(array_view(b), 0))))
        +% one(mask_all(simd_eq(simd_bitcast<Simd[4] usize>(src), load_le<Simd[4] usize>(array_view(b), 0))))
        +% one(mask_all(simd_eq(simd_bitcast<Simd[4] isize>(src), load_le<Simd[4] isize>(array_view(b), 0))))
}

// Each float lane's bits against the integer window at its width.
fn floats[p: Panic](b: &Array[64] u8, src: Simd[32] u8) -> Int {
    let f = simd_bitcast<Simd[8] f32>(src);
    let d = simd_bitcast<Simd[4] f64>(src);
    let ok = 0;
    let k = 0usize;
    loop {
        if k < 8usize {
            ok = ok +% one(fto_bits(simd_lane(f, k)) == load_le<u32>[p](array_view(b), k *% 4usize));
            k = k +% 1usize
        } else { break }
    };
    let k = 0usize;
    loop {
        if k < 4usize {
            ok = ok +% one(fto_bits(simd_lane(d, k)) == load_le<u64>[p](array_view(b), k *% 8usize));
            k = k +% 1usize
        } else { break }
    };
    ok
}

// Lanes whose little-endian values are written out: byte `k` of the lane is its `256^k` digit.
fn anchors(src: Simd[32] u8) -> Int {
    one(simd_lane(simd_bitcast<Simd[16] u16>(src), 1usize) == 29261u16)
        +% one(simd_lane(simd_bitcast<Simd[32] i8>(src), 4usize) == 0i8 -% 105i8)
        +% one(simd_lane(simd_bitcast<Simd[8] u32>(src), 0usize) == 1917659139u32)
        +% one(simd_lane(simd_bitcast<Simd[16] i16>(src), 2usize) == 0i16 -% 17257i16)
        +% one(simd_lane(simd_bitcast<Simd[4] i64>(src), 3usize) == 9104365364674142331i64)
}

// Every ordered pair of lane types, each step's bytes the source's.
fn walk(src: Simd[32] u8) -> Int {
    let ok = 0;
    let x = src;
    let x = simd_bitcast<Simd[32] u8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] i8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] u8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] u16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] u8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] i16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] u8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] u32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] u8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] i32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] u8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] u64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] u8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] i64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] u8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] usize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] u8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] isize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] u8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] f32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] u8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] f64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] i8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] i8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] u16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] i8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] i16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] i8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] u32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] i8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] i32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] i8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] u64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] i8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] i64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] i8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] usize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] i8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] isize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] i8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] f32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] i8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] f64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] u16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] u16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] i16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] u16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] u32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] u16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] i32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] u16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] u64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] u16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] i64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] u16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] usize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] u16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] isize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] u16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] f32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] u16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] f64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] i16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] i16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] u32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] i16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] i32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] i16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] u64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] i16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] i64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] i16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] usize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] i16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] isize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] i16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] f32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[16] i16>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] f64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] u32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] u32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] i32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] u32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] u64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] u32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] i64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] u32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] usize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] u32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] isize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] u32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] f32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] u32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] f64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] i32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] i32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] u64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] i32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] i64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] i32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] usize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] i32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] isize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] i32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] f32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] i32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] f64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] u64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] u64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] i64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] u64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] usize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] u64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] isize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] u64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] f32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] u64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] f64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] i64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] i64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] usize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] i64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] isize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] i64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] f32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] i64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] f64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] usize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] usize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] isize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] usize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] f32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] usize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] f64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] isize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] isize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] f32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] isize>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] f64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] f32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[8] f32>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] f64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[4] f64>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    let x = simd_bitcast<Simd[32] u8>(x); ok = ok +% same(simd_bitcast<Simd[32] u8>(x), src);
    ok
}

fn main[p: Panic]() -> Int {
    let b: Array[64] u8 = array_repeat(0u8, 64);
    let src = simd_splat<Simd[32] u8>(0u8);
    let k = 0usize;
    loop {
        if k < 32usize {
            let x = wrap<usize, u8>(k *% 37usize +% 3usize);
            byte_set[p](array_view_mut(&mut b), k, x);
            byte_set[p](array_view_mut(&mut b), k +% 32usize, x);
            src = simd_with_lane(src, k, x);
            k = k +% 1usize
        } else { break }
    };
    let lo = simd_bitcast<Simd[2] f64>(load_le<Simd[16] u8>(array_view(&b), 0));
    let wide = simd_bitcast<Simd[8] u64>(load_le<Simd[64] u8>(array_view(&b), 0));
    let sizes = one(fto_bits(simd_lane(lo, 1usize)) == load_le<u64>(array_view(&b), 8))
        +% one(mask_all(simd_eq(wide, load_le<Simd[8] u64>(array_view(&b), 0))));
    ints(&b, src) +% floats[p](&b, src) +% anchors(src) +% sizes +% walk(src)
}
