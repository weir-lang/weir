// corpus.md §5.Z.1 A-copy-bytes-proved ✅ R-EntryFact: `copy_bytes` without `[p]` is the proved form, entering with `src.len == dst.len`; a guard on the two lengths establishes it for a window of run-time length (decision 4501)
// `n` is 3, read from a byte, so only the guard proves `slice_mut(&mut d, 0, n)` and `slice(&s, 1, n + 1)` equally long; the copy moves 1, 2, 3 to bytes 0..3 of `d`. Value 1 + 2 + 3 + 0 = 6.
//~ OUTCOME value 6
fn main[p: Panic]() -> Int {
    let s: Bytes[4] = bytes_new(4);
    byte_set[p](&mut s, 0, 3u8); byte_set[p](&mut s, 1, 1u8); byte_set[p](&mut s, 2, 2u8); byte_set[p](&mut s, 3, 3u8);
    let n = from<u8, usize>(byte_at[p](&s, 0));
    let d: Bytes[4] = bytes_new(4);
    let dst = slice_mut[p](&mut d, 0, n);
    let src = slice[p](&s, 1, n +% 1usize);
    if bytes_len(dst) == bytes_len(src) { copy_bytes(dst, src) } else { () };
    from<u8, Int>(byte_at[p](&d, 0)) +% from<u8, Int>(byte_at[p](&d, 1)) +% from<u8, Int>(byte_at[p](&d, 2)) +% from<u8, Int>(byte_at[p](&d, 3))
}
