// corpus.md §5.Z.1 A-bytes-put-str ✅ R-PanicSite

// `put_str` and `put_bytes` copy at `at` and return the end: 2 then 4, with the copied bytes in place.
//~ OUTCOME value 1
fn main[p: Panic]() -> Int {
    let b: Bytes[8] = bytes_new(8);
    let src: Bytes[2] = bytes_new(2);
    byte_set[p](&mut src, 0, 9u8);
    let at = put_str[p](&mut b, 0, "hi");
    let end = put_bytes[p](&mut b, at, &src);
    if at == 2usize { if end == 4usize { if byte_at[p](&b, 2) == 9u8 { 1 } else { 0 } } else { 0 } } else { 0 }
}
