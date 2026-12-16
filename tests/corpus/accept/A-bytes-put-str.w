// corpus.md §5.Z.1 A-bytes-put-str ✅ R-PanicSite

// `put_str` and `put_bytes` copy at `at` and return the end: 2 then 4, with the copied bytes in place.
//~ OUTCOME value 1
fn main[p: Panic]() -> Int {
    let b: Array[8] u8 = array_repeat(0u8, 8);
    let src: Array[2] u8 = array_repeat(0u8, 2);
    byte_set[p](array_view_mut(&mut src), 0, 9u8);
    let at = put_str[p](array_view_mut(&mut b), 0, "hi");
    let end = put_bytes[p](array_view_mut(&mut b), at, array_view(&src));
    if at == 2usize { if end == 4usize { if byte_at[p](array_view(&b), 2) == 9u8 { 1 } else { 0 } } else { 0 } } else { 0 }
}
