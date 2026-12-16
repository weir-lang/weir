// corpus.md §5.Z.1 A-bytes-put-dec ✅ R-PanicSite

// A decimal writer over `byte_set`: `put_dec` writes the digits of `n`, most significant first, at `at` and returns the end. 205 writes "205" into a `Array[4] u8`, ends at 3, and reads back as the three digit bytes.
//~ OUTCOME value 1
fn put_dec[p: Panic](b: &mut Slice u8, at: usize, n: u8) -> usize {
    let end = if n < 10u8 { at } else { put_dec[p](b, at, div[p](n, 10u8)) };
    byte_set[p](b, end, 48u8 +% rem[p](n, 10u8));
    add[p](end, 1usize)
}
fn main[p: Panic]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let end = put_dec[p](array_view_mut(&mut b), 0usize, 205u8);
    if end == 3usize { if byte_at[p](array_view(&b), 0) == 50u8 { if byte_at[p](array_view(&b), 1) == 48u8 { if byte_at[p](array_view(&b), 2) == 53u8 { 1 } else { 0 } } else { 0 } } else { 0 } } else { 0 }
}
