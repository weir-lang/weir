// corpus.md §5.W.22 R-simd-lookup16-lane ❌ W-Type: `simd_lookup16(v, t)` takes a `Simd[n] u8` of at least 16 lanes and a table of `u8` lanes, 16 of them or `n`: an index vector of `i8` lanes or of 8 lanes, a table of `u16` lanes, and a 32-lane table for 64 indices (neither 16 lanes nor the indices') are W-Type (decisions 7420, 7481)
//~ ERROR W-Type @12
//~ ERROR W-Type @13
//~ ERROR W-Type @14
//~ ERROR W-Type @15
fn main() -> Int {
    let t = simd_splat<Simd[16] u8>(1u8);
    let v = simd_splat<Simd[32] u8>(2u8);
    let w = simd_splat<Simd[64] u8>(2u8);
    let s = simd_splat<Simd[16] i8>(2i8);
    let n = simd_splat<Simd[8] u8>(2u8);
    let a = simd_lookup16(s, t);
    let b = simd_lookup16(n, t);
    let c = simd_lookup16(v, simd_splat<Simd[16] u16>(1u16));
    let d = simd_lookup16(w, v);
    0
}
