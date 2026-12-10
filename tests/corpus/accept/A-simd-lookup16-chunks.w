// corpus.md §5.W.22 A-simd-lookup16-chunks ✅ W-Type: `simd_lookup16(v, t)` with a table of `v`'s own lane count looks each 16-lane chunk of `v` up in the same chunk of `t`, lane `k` the lane `(k - k % 16) + (v[k] & 15)` of `t`, at 16, 32 and 64 lanes, each lane equal to a scalar lookup; a constant index vector permutes each chunk of a data table (decision 7481)
// Index byte `k` is `37k + 3` modulo 256, so its nibble takes every value in each 16 lanes and its high nibble is set in most; table lane `j` is `7j + 1` modulo 256, different in every chunk. Every lane of the 16-, 32- and 64-lane lookups matches (112), and the reversing permutation of a 32-lane table read back reverses each half (32): 144. Natively one `pshufb` per 16 lanes at SSSE3 and `tbl` per 16 on AArch64; a constant index vector is one `vpshufb ymm` per 32 lanes at AVX2.
//~ OUTCOME value 144
//~ EVERY value 144
fn idx(k: usize) -> u8 { wrap<usize, u8>(k *% 37usize +% 3usize) }

fn tab(j: usize) -> u8 { wrap<usize, u8>(j *% 7usize +% 1usize) }

fn one(ok: Bool) -> Int { if ok { 1 } else { 0 } }

// Lane `k` of the lookup against table lane `(k - k % 16) + (idx(k) & 15)`.
fn same(got: u8, k: usize) -> Int {
    one(got == tab(k -% bit_and(k, 15usize) +% from<u8, usize>(bit_and(idx(k), 15u8))))
}

fn lanes16() -> Int {
    let v = simd_splat<Simd[16] u8>(0u8);
    let t = simd_splat<Simd[16] u8>(0u8);
    let k = 0usize;
    loop {
        if k < 16usize { v = simd_with_lane(v, k, idx(k)); t = simd_with_lane(t, k, tab(k)); k = k +% 1usize } else { break }
    };
    let r = simd_lookup16(v, t);
    let ok = 0;
    let k = 0usize;
    loop { if k < 16usize { ok = ok +% same(simd_lane(r, k), k); k = k +% 1usize } else { break } };
    ok
}

fn lanes32() -> Int {
    let v = simd_splat<Simd[32] u8>(0u8);
    let t = simd_splat<Simd[32] u8>(0u8);
    let k = 0usize;
    loop {
        if k < 32usize { v = simd_with_lane(v, k, idx(k)); t = simd_with_lane(t, k, tab(k)); k = k +% 1usize } else { break }
    };
    let r = simd_lookup16(v, t);
    let ok = 0;
    let k = 0usize;
    loop { if k < 32usize { ok = ok +% same(simd_lane(r, k), k); k = k +% 1usize } else { break } };
    ok
}

fn lanes64() -> Int {
    let v = simd_splat<Simd[64] u8>(0u8);
    let t = simd_splat<Simd[64] u8>(0u8);
    let k = 0usize;
    loop {
        if k < 64usize { v = simd_with_lane(v, k, idx(k)); t = simd_with_lane(t, k, tab(k)); k = k +% 1usize } else { break }
    };
    let r = simd_lookup16(v, t);
    let ok = 0;
    let k = 0usize;
    loop { if k < 64usize { ok = ok +% same(simd_lane(r, k), k); k = k +% 1usize } else { break } };
    ok
}

// The indices 15, 14, …, 0 in each half, as a packer's constant shuffle: each half of the
// data reversed, lane `k` the data's lane `(k - k % 16) + 15 - k % 16`.
fn reversed() -> Int {
    let rev = simd_from_array([15u8, 14u8, 13u8, 12u8, 11u8, 10u8, 9u8, 8u8, 7u8, 6u8, 5u8, 4u8, 3u8, 2u8, 1u8, 0u8, 31u8, 30u8, 29u8, 28u8, 27u8, 26u8, 25u8, 24u8, 23u8, 22u8, 21u8, 20u8, 19u8, 18u8, 17u8, 16u8]);
    let t = simd_splat<Simd[32] u8>(0u8);
    let k = 0usize;
    loop { if k < 32usize { t = simd_with_lane(t, k, tab(k)); k = k +% 1usize } else { break } };
    let r = simd_lookup16(rev, t);
    let ok = 0;
    let k = 0usize;
    loop {
        if k < 32usize {
            let base = k -% bit_and(k, 15usize);
            ok = ok +% one(simd_lane(r, k) == tab(base +% 15usize -% bit_and(k, 15usize)));
            k = k +% 1usize
        } else { break }
    };
    ok
}

fn main() -> Int {
    lanes16() +% lanes32() +% lanes64() +% reversed()
}
