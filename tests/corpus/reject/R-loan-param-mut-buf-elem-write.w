// corpus.md §5.S.2 R-loan-param-mut-buf-elem-write ❌ R-Loan: R-loan-param-mut-elem-write over a `Buf`, the element lent by `Buf::index_mut_checked` (hole 9090)
// The write through `t1` goes through the caller's `&mut` that `t0`'s storage holds and ends `v`'s loan of `t0` (R-Loan clause 15), as Rust's E0502 does. Unchecked the run is quiet: frozen-referent freezes the `Buf` `v` reaches but not its raw element storage (decision 9090's backlog), so this case protects the rule, not a monitor. Since decision 13714 the shared borrow of the holder ends the element range's exclusive loan too, taken through the `&mut` it holds, so the next use of that range is a second R-Loan pair, as Rust's E0502 at the shared borrow (review r13701-closure2, rs/ew*.rs).
//~ ERROR R-Loan @9
//~ ERROR R-Loan @10
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_checked as buf_get_checked, Buf::index_mut_checked as buf_mut_checked};
fn f[pn: Panic](t0: &mut Buf<Int>) -> Int {
    let t1 = buf_mut_checked<Int>[pn](&mut *t0, 0usize);
    let v = &t0;
    *t1 = 22;
    buf_get_checked<Int>[pn](&**v, 0usize)
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let n = buf_with_capacity<Int>[al](1usize);
    buf_push<Int>[al](&mut n, 1);
    let res = f[pn](&mut n);
    destroy[al] n;
    res
}
