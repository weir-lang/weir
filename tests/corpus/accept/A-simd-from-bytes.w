// corpus.md §5.W.22 A-simd-from-bytes ✅ W-Type: `simd_from_array(b)` of a `Bytes[n]` is the `Simd[n] u8` whose lane `k` is byte `k` of `b`, as of the `Array[n] u8` of the same bytes: a byte table's `const` (surface `const T: [u8; 16]`) is a lookup table, and a local's vector is a copy, so writing the bytes after leaves it as it was (decision 7493)
// The `const` table maps each nibble to its square's low byte; a local `Bytes[32]` holds 3 at byte 31 when its vector is made and 9 after. Every one of the 6 checks holds, in the interpreter and natively (a vector load of the bytes' storage).
//~ OUTCOME value 6
//~ EVERY value 6
const SQUARES: Bytes[16] = {
    let b = bytes_new(16usize);
    let k = 0usize;
    loop {
        if k < 16usize {
            byte_set(&mut b, k, wrap<usize, u8>(k *% k));
            k = k +% 1usize
        } else { break }
    };
    b
};

fn one(ok: Bool) -> Int { if ok { 1 } else { 0 } }

fn main() -> Int {
    let t = simd_from_array(SQUARES);
    let idx = simd_with_lane(simd_splat<Simd[16] u8>(3u8), 1usize, 255u8);
    let sq = simd_lookup16(idx, t);
    let local = bytes_new(32usize);
    byte_set(&mut local, 31usize, 3u8);
    let v = simd_from_array(local);
    byte_set(&mut local, 31usize, 9u8);
    let w = simd_from_array(local);
    one(simd_lane(t, 15usize) == 225u8)
        +% one(simd_lane(sq, 0usize) == 9u8)
        +% one(simd_lane(sq, 1usize) == 225u8)
        +% one(simd_lane(v, 31usize) == 3u8)
        +% one(simd_lane(v, 0usize) == 0u8)
        +% one(simd_lane(w, 31usize) == 9u8)
}
