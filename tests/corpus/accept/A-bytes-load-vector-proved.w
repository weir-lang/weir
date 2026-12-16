// corpus.md §5.Z.1 A-bytes-load-vector-proved ✅ R-EntryFact: `load_le` and `store_le` at `Simd[32] u8` and `load_be` at `Simd[4] u32` without `[p]` are proved by `at + n * size(T) <= b.len`, as a scalar window by `at + size(T) <= b.len`: a constant window inside a `Array[64] u8`, and a loop guarded by `i <= b.len - 32` (decision 7410)
// `count` counts the bytes equal to `c` 32 at a time; the store fills bytes 32..64 with 7, so it counts 32, and the `u32` lanes 0 to 3 of the first sixteen bytes are zero. The two checks hold.
//~ OUTCOME value 2
fn one(ok: Bool) -> Int {
    if ok { 1 } else { 0 }
}

fn count(b: &Slice u8, c: u8) -> usize {
    let n = 0usize;
    let i = 0usize;
    if 32usize <= bytes_len(b) {
        let last = sub_proved(bytes_len(b), 32usize);
        loop {
            if i > last { break } else {
                n = n +% mask_count(simd_eq(load_le<Simd[32] u8>(b, i), simd_splat<Simd[32] u8>(c)));
                i = i +% 32usize
            }
        }
    } else { () };
    n
}

fn main() -> Int {
    let b: Array[64] u8 = array_repeat(0u8, 64);
    store_le(array_view_mut(&mut b), 32, simd_splat<Simd[32] u8>(7u8));
    let z = load_be<Simd[4] u32>(array_view(&b), 0);
    one(count(array_view(&b), 7u8) == 32usize) +% one(simd_reduce_or(z) == 0u32)
}
