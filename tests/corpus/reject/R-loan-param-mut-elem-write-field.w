// corpus.md §5.S.2 R-loan-param-mut-elem-write-field ❌ R-Loan: R-loan-param-mut-elem-write with the `&mut` held in a by-value struct parameter's field, `v = &s.r` (hole 9090)
// The element range lends from `*s.r`, which the caller's `&mut` held in `s.r` points to: the write through it ends `v`'s loan of `s.r` (R-Loan clause 15). Unchecked, frozen-referent reports the read. Since decision 13714 the shared borrow of the holder ends the element range's exclusive loan too, taken through the `&mut` it holds, so the next use of that range is a second R-Loan pair, as Rust's E0502 at the shared borrow (review r13701-closure2, rs/ew*.rs).
//~ ERROR R-Loan @11
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
use std::slice::{index_mut as elem_mut};
struct S: forget { r: &mut Array[2] Int }
fn f(s: S) -> Int {
    let e = elem_mut<Int>(array_view_mut(&mut *s.r), 0usize);
    let v = &s.r;
    *e = 22;
    array_get(&**v, 0usize)
}
fn main() -> Int { let n = [1, 2]; f(S { r: &mut n }) }
