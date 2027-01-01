// corpus.md §5.S.2 R-loan-param-mut-elem-write-subrange ❌ R-Loan: R-loan-param-mut-elem-write with the element lent from a range of the view, `index_mut_checked(range_mut(h, 0, 1), 0)` (hole 9090)
// `e` lends from the range `s`, which lends from the view of `*r`: the write through it goes through what the outermost range lends from, the caller's `&mut` `r`'s storage holds, and ends `v`'s loan of `r` (R-Loan clause 15). Unchecked, frozen-referent reports the read. Since decision 13714 the shared borrow of the holder ends the element range's exclusive loan too, taken through the `&mut` it holds, so the next use of that range is a second R-Loan pair, as Rust's E0502 at the shared borrow (review r13701-closure2, rs/ew*.rs).
//~ ERROR R-Loan @12
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
use std::slice::{index_mut_checked as elem_mut_checked, range_mut as sub_mut};
fn f[pn: Panic](r: &mut Array[2] Int) -> Int {
    let h = array_view_mut(r);
    let s = sub_mut<Int>(h, 0usize, 1usize);
    let e = elem_mut_checked<Int>[pn](s, 0usize);
    let v = &r;
    *e = 22;
    array_get(&**v, 0usize)
}
fn main[pn: Panic]() -> Int { let n = [1, 2]; f[pn](&mut n) }
