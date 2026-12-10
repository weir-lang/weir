// corpus.md §5.Z.1 A-event-bytes ✅ R-Bytes: `event` of a borrow of bytes traces their text, each byte outside well-formed UTF-8, and each NUL, as U+FFFD, as `Stderr.write_bytes` does (decision 4509)
// `hi`, then `a` and 255, which is no UTF-8: trace `hi, a\u{FFFD}`; a `Str` event is traced as before.
//~ OUTCOME value 0
//~ TRACE hi, a�, done
fn main[p: Panic]() -> Int {
    let b: Bytes[2] = bytes_new(2);
    byte_set[p](&mut b, 0, 104u8);
    byte_set[p](&mut b, 1, 105u8);
    event(&b);
    let c: Bytes[2] = bytes_new(2);
    byte_set[p](&mut c, 0, 97u8);
    byte_set[p](&mut c, 1, 255u8);
    event(slice[p](&c, 0, 2));
    event("done");
    0
}
