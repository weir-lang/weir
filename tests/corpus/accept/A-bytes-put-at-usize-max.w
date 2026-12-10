// corpus.md §5.Z.1 A-bytes-put-at-usize-max ✅ R-PanicSite

// `put_str` at `usize::MAX` into a 3-byte slice does not fit: the run halts at the program's `Panic`, and the byte before the slice is never written.
//~ OUTCOME halt "put does not fit"
//~ TRACE fatal:put does not fit
fn main[p: Panic]() -> Int {
    let b: Bytes[4] = bytes_new(4);
    let s = slice_mut[p](&mut b, 1, 4);
    put_str[p](s, 18446744073709551615usize, "x");
    if byte_at[p](&b, 0) == 120u8 { 1 } else { 0 }
}
