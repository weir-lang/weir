// corpus.md §5.S.7 A-mut-copy-shared-param ✅ value 1: a copy of the parameter `m: &mut Slice u8` handed for an `&Slice u8` parameter is the shared reborrow `&*m`: the shared view `s` of `*m` stays live across the call (decision 7940)
// Where an `&T` is expected the copy is `&*m` (R-Loan clause 14; R-Bytes coerces `&mut Slice u8` to `&Slice u8` at a call argument), which writes nothing and ends no shared loan, as the surface's `slice_mut(b, n, bytes_len(b))` needs.
//~ OUTCOME value 1
fn first[p: Panic](v: &Slice u8) -> u8 { byte_at[p](v, 0) }
fn g[p: Panic](m: &mut Slice u8) -> Int {
    let s = slice[p](&*m, 0, 4);
    let x = first[p](&*m);
    let y = first[p](s);
    if x == y { 1 } else { 0 }
}
fn main[p: Panic]() -> Int {
    let b: Array[8] u8 = array_repeat(0u8, 8);
    byte_set[p](array_view_mut(&mut b), 0, 5u8);
    g[p](array_view_mut(&mut b))
}
