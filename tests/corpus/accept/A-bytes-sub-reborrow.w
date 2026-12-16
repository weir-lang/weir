// corpus.md §5.Z.1 A-bytes-sub-reborrow ✅ R-Loan

// `slice` gives a shared `&Slice u8` view that a function taking `&Slice u8` reads. The view ends before the `&mut` write, so the write is accepted.
//~ OUTCOME value 1
fn first[p: Panic](v: &Slice u8) -> u8 { byte_at[p](v, 0) }
fn main[p: Panic]() -> Int {
    let b: Array[8] u8 = array_repeat(0u8, 8);
    byte_set[p](array_view_mut(&mut b), 0, 5u8);
    let s = slice[p](array_view(&b), 0, 4);
    let x = first[p](s);
    byte_set[p](array_view_mut(&mut b), 0, 6u8);
    if x == 5u8 { 1 } else { 0 }
}
