// corpus.md §5.S.2 R-frozen-span-store-under-borrow ❌ R-Loan: a byte stored through a `slice_mut` span of `b` while a shared borrow of `b` is live; a store through a span writes the place holding its byte array
// `byte_put(s, …)` writes through `s`, which holds the loan `&mut b`, and ends `w`'s loan of `b` (R-Loan clause 15), so `byte_at(w, …)` is R-Loan. Unchecked, the span names its object but not where it lives: `slice_mut` recorded `b` as its home (`M::homes`), so the store stamps the object and `b` (`stamp_bytes`, decision 6700), and the walk of `w` meets `b` written after `w` was taken: frozen-referent.
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
fn main() -> u8 {
    let b = array_repeat(0u8, 4);
    let s = slice_mut(array_view_mut(&mut b), 0usize, 2usize);
    let w = &b;
    byte_put(s, 0usize, 7u8);
    byte_at(array_view(w), 0usize)
}
