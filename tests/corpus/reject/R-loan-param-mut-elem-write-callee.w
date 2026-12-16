// corpus.md §5.S.2 R-loan-param-mut-elem-write-callee ❌ R-Loan: R-loan-param-mut-elem-write with the write made by a callee handed the element, `set(e)` (hole 9090)
// The callee's footprint writes through `e`, the element range lent from `*r`: that write goes through the caller's `&mut` that `r`'s storage holds and ends `v`'s loan of `r` (R-Loan clause 15). Unchecked, frozen-referent reports the read. Since decision 13714 the shared borrow of the holder ends the element range's exclusive loan too, taken through the `&mut` it holds, so the next use of that range is a second R-Loan pair, as Rust's E0502 at the shared borrow (review r13701-closure2, rs/ew*.rs).
//~ ERROR R-Loan @11
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
use std::slice::{index_mut as elem_mut};
fn set(x: &mut Int) -> Unit { *x = 22 }
fn f(r: &mut Array[2] Int) -> Int {
    let e = elem_mut<Int>(array_view_mut(r), 0usize);
    let v = &r;
    set(e);
    array_get(&**v, 0usize)
}
fn main() -> Int { let n = [1, 2]; f(&mut n) }
