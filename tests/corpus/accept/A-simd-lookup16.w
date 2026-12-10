// corpus.md §5.W.22 A-simd-lookup16 ✅ W-Type: `simd_lookup16(v, t)` gives lane `k` of a `Simd[n] u8` (`n >= 16`) the lane `v[k] & 15` of the 16-lane table `t`, at 16, 32 and 64 lanes, each lane equal to a scalar lookup in the table as an array (decision 7420)
// Index byte `k` is `37k + 3` modulo 256, so its nibble `5k + 3` takes every value in each 16 lanes and its high nibble is set in most: every lane of the 16-, 32- and 64-lane lookups matches, 112 lanes. Natively one `pshufb` per 16 lanes at SSSE3, one `vpshufb ymm` per 32 at AVX2.
//~ OUTCOME value 112
//~ EVERY value 112
fn idx(k: usize) -> u8 { wrap<usize, u8>(k *% 37usize +% 3usize) }

fn one(ok: Bool) -> Int { if ok { 1 } else { 0 } }

// Lane `k` of the lookup against element `idx(k) & 15` of `tab`.
fn same[p: Panic](tab: &Array[16] u8, got: u8, k: usize) -> Int {
    one(got == array_get[p](tab, from<u8, usize>(bit_and(idx(k), 15u8))))
}

fn table(tab: &Array[16] u8) -> Simd[16] u8 {
    let t = simd_splat<Simd[16] u8>(0u8);
    let k = 0usize;
    loop {
        if k < 16usize {
            t = simd_with_lane(t, k, array_get(tab, k));
            k = k +% 1usize
        } else { break }
    };
    t
}

fn lanes16[p: Panic](tab: &Array[16] u8) -> Int {
    let v = simd_splat<Simd[16] u8>(0u8);
    let k = 0usize;
    loop { if k < 16usize { v = simd_with_lane(v, k, idx(k)); k = k +% 1usize } else { break } };
    let r = simd_lookup16(v, table(tab));
    let ok = 0;
    let k = 0usize;
    loop { if k < 16usize { ok = ok +% same[p](tab, simd_lane(r, k), k); k = k +% 1usize } else { break } };
    ok
}

fn lanes32[p: Panic](tab: &Array[16] u8) -> Int {
    let v = simd_splat<Simd[32] u8>(0u8);
    let k = 0usize;
    loop { if k < 32usize { v = simd_with_lane(v, k, idx(k)); k = k +% 1usize } else { break } };
    let r = simd_lookup16(v, table(tab));
    let ok = 0;
    let k = 0usize;
    loop { if k < 32usize { ok = ok +% same[p](tab, simd_lane(r, k), k); k = k +% 1usize } else { break } };
    ok
}

fn lanes64[p: Panic](tab: &Array[16] u8) -> Int {
    let v = simd_splat<Simd[64] u8>(0u8);
    let k = 0usize;
    loop { if k < 64usize { v = simd_with_lane(v, k, idx(k)); k = k +% 1usize } else { break } };
    let r = simd_lookup16(v, table(tab));
    let ok = 0;
    let k = 0usize;
    loop { if k < 64usize { ok = ok +% same[p](tab, simd_lane(r, k), k); k = k +% 1usize } else { break } };
    ok
}

fn main[p: Panic]() -> Int {
    let tab = [3u8, 141u8, 0u8, 255u8, 17u8, 64u8, 9u8, 200u8, 33u8, 1u8, 128u8, 77u8, 250u8, 5u8, 99u8, 42u8];
    lanes16[p](&tab) +% lanes32[p](&tab) +% lanes64[p](&tab)
}
