// corpus.md §5.S.2 R-loan-param-mut-elem-write ❌ R-Loan: `fn f(r: &mut Array[2] Int)` borrows `v = &r`, writes element 0 through a view's element range of `*r` and reads `**v` (hole 9090)
// R-loan-param-mut-reborrow-write's shape with the write through an element range: `e` is element 0 of the range `get_mut` lends from the view of `*r`, so the write through it goes through the caller's `&mut` that `r`'s storage holds and ends `v`'s loan of `r` (R-Loan clause 15), and `**v` is R-Loan. Unchecked, frozen-referent reports the read. Since decision 13714 the shared borrow of the holder ends the element range's exclusive loan too, taken through the `&mut` it holds, so the next use of that range is a second R-Loan pair, as Rust's E0502 at the shared borrow (review r13701-closure2, rs/ew*.rs).
//~ ERROR R-Loan @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
use std::slice::{index_mut as elem_mut};
fn f(r: &mut Array[2] Int) -> Int {
    let e = elem_mut<Int>(array_view_mut(r), 0usize);
    let v = &r;
    *e = 22;
    array_get(&**v, 0usize)
}
fn main() -> Int { let n = [1, 2]; f(&mut n) }
