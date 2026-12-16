// corpus.md §5.Z.1 A-bytes-put-bytes-at-usize-max ✅ R-PanicSite

// `put_bytes` at `usize::MAX` does not fit either: the end overflows no index, the run halts at the program's `Panic`.
//~ OUTCOME halt "put does not fit"
//~ TRACE fatal:put does not fit
fn main[p: Panic]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let src: Array[1] u8 = array_repeat(0u8, 1);
    put_bytes[p](array_view_mut(&mut b), 18446744073709551615usize, array_view(&src));
    1
}
