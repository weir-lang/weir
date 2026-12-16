// corpus.md §5.Z.1 A-event-bytes ✅ R-Bytes: `event` of a borrow of bytes traces their text, each byte outside well-formed UTF-8, and each NUL, as U+FFFD, as `Stderr.write_bytes` does (decision 4509)
// `hi`, then `a` and 255, which is no UTF-8: trace `hi, a\u{FFFD}`; a `Str` event is traced as before.
//~ OUTCOME value 0
//~ TRACE hi, a�, done
fn main[p: Panic]() -> Int {
    let b: Array[2] u8 = array_repeat(0u8, 2);
    byte_set[p](array_view_mut(&mut b), 0, 104u8);
    byte_set[p](array_view_mut(&mut b), 1, 105u8);
    event(array_view(&b));
    let c: Array[2] u8 = array_repeat(0u8, 2);
    byte_set[p](array_view_mut(&mut c), 0, 97u8);
    byte_set[p](array_view_mut(&mut c), 1, 255u8);
    event(slice[p](array_view(&c), 0, 2));
    event("done");
    0
}
