// corpus.md §5.M.5 A-stderr-bytes-root ✅ The root's `Stderr.write_bytes` writes a view's bytes as a `stderr:` trace event, each byte outside well-formed UTF-8 and each NUL as U+FFFD, so a diagnostic can name a path the program was handed (decision 4185)
// `f`, `é` (two bytes, kept), a lone `0xFF`, a NUL, a truncated three-byte sequence (`0xE2 0x82`, two replacements) and `g`: the event is `f`, `é`, four U+FFFD and `g`. `write` of a `Str` is unchanged.
//~ OUTCOME value 0
//~ TRACE stderr:plain, stderr:fé����g
fn main[e: Stderr]() -> Int {
    e.write("plain");
    let b = array_repeat(0u8, 8);
    byte_put(array_view_mut(&mut b), 0usize, 102u8);
    byte_put(array_view_mut(&mut b), 1usize, 195u8);
    byte_put(array_view_mut(&mut b), 2usize, 169u8);
    byte_put(array_view_mut(&mut b), 3usize, 255u8);
    byte_put(array_view_mut(&mut b), 4usize, 0u8);
    byte_put(array_view_mut(&mut b), 5usize, 226u8);
    byte_put(array_view_mut(&mut b), 6usize, 130u8);
    byte_put(array_view_mut(&mut b), 7usize, 103u8);
    e.write_bytes(array_view(&b));
    0
}
