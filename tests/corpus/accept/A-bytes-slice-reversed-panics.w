// corpus.md §5.K.52 A-bytes-slice-reversed-panics ✅ R-PanicSite: `slice[p](&b, 3, 2)` has `lo > hi` with both in range, so it panics through `p`
// (kills `src/interp/bytes.rs:202:30: replace && with || in M<'a, 'p, 't>::bytes_op`, `src/interp/bytes.rs:202:42: replace && with || in M<'a, 'p, 't>::bytes_op`, `src/interp/bytes.rs:125:28: replace && with || in M<'a, 'p, 't>::byte_trap`) Each bound alone holds (`lo >= 0`, `hi <= len`); the panic site panics through its `Panic` rather than firing the `fact` monitor, which only the proved form without one does.
//~ OUTCOME halt "slice out of bounds"
//~ TRACE fatal:slice out of bounds
fn main[p: Panic]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let s = slice[p](array_view(&b), 3, 2);
    1
}
