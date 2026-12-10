// corpus.md §5.Z.1 A-bytes-sub-reborrow ✅ R-Loan

// `slice` gives a shared `&Bytes` view that a function taking `&Bytes` reads. The view ends before the `&mut` write, so the write is accepted.
//~ OUTCOME value 1
fn first[p: Panic](v: &Bytes) -> u8 { byte_at[p](v, 0) }
fn main[p: Panic]() -> Int {
    let b: Bytes[8] = bytes_new(8);
    byte_set[p](&mut b, 0, 5u8);
    let s = slice[p](&b, 0, 4);
    let x = first[p](s);
    byte_set[p](&mut b, 0, 6u8);
    if x == 5u8 { 1 } else { 0 }
}
