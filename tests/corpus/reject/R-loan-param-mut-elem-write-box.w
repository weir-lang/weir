// corpus.md §5.S.2 R-loan-param-mut-elem-write-box ❌ R-Loan: R-loan-param-mut-elem-write with the `&mut` held in a `Box` behind a parameter's `&mut`, `v = &**t0` (hole 9090)
// The element range lends from `***t0`, a stand-in two levels below the parameter's referent: the write through it ends `v`'s loan of the box's contents (R-Loan clause 15). Unchecked, frozen-referent reports the read. Since decision 13714 the shared borrow of the holder ends the element range's exclusive loan too, taken through the `&mut` it holds, so the next use of that range is a second R-Loan pair, as Rust's E0502 at the shared borrow (review r13701-closure2, rs/ew*.rs).
//~ ERROR R-Loan @10
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
use std::slice::{index_mut_checked as slice_mut_checked};
fn f[pn: Panic](t0: &mut Box[heap] &mut Array[2] Int) -> Int {
    let t1 = slice_mut_checked<Int>[pn](array_view_mut(&mut ***t0), 0usize);
    let v = &**t0;
    *t1 = 22;
    array_get(&**v, 0usize)
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let n = [1, 2];
    let m = new[al] (&mut n);
    let r = f[pn](&mut m);
    destroy[al] m;
    r
}
