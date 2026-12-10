// corpus.md §5.Z.1 A-bytes-put-bytes-at-usize-max ✅ R-PanicSite

// `put_bytes` at `usize::MAX` does not fit either: the end overflows no index, the run halts at the program's `Panic`.
//~ OUTCOME halt "put does not fit"
//~ TRACE fatal:put does not fit
fn main[p: Panic]() -> Int {
    let b: Bytes[4] = bytes_new(4);
    let src: Bytes[1] = bytes_new(1);
    put_bytes[p](&mut b, 18446744073709551615usize, &src);
    1
}
