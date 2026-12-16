// corpus.md §5.S.2 R-frozen-bytes-written-under-borrow ❌ R-Loan: a byte of a byte array local written through `&mut b` while a shared borrow of `b` is live; bytes are no handle, so they are frozen
// `byte_set(m, …)` writes through argument 1, which ends `w`'s loan of `b` (R-Loan clause 15), so `byte_at(w, …)` is R-Loan. Unchecked, the write stamps the byte array object and `b`, the place holding it (`stamp_bytes`), and the walk of `w` meets `b` written after `w` was taken: frozen-referent, which saw no byte store before decision 6700.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
fn main() -> u8 {
    let b = array_repeat(0u8, 4);
    let m = &mut b;
    let w = &b;
    byte_set(array_view_mut(m), 1usize, 7u8);
    byte_at(array_view(w), 1usize)
}
