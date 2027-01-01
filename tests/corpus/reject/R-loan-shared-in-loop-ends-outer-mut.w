// corpus.md §5.S.4 R-loan-shared-in-loop-ends-outer-mut ❌ R-Loan: A-loan-shared-in-loop-ends-outer-mut's neighbours, the `&mut` used after the loop whose shared borrow ended it: the view `x` read (`view`), and `m` written while the loop's `r = &n` is read after (`local`); R-Loan where it is used, never R-Escape at the iteration's end (decision 7319)
// Before decision 7319 `view` also reported R-Escape at the `let x`: the dead generation of its element-range loan was a node of the iteration. Only `local`'s write is a dynamic violation (frozen-referent); a read through an ended `&mut` changes nothing a monitor watches, so `view`'s is static only.
//~ ERROR R-Loan @13
//~ ERROR R-Loan @23
//~ UNCHECKED violation frozen-referent
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut_checked as buf_slice_mut_checked, Buf::index_ref_checked as buf_get_ref_checked};
fn view[a: Alloc, f: Free, pn: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](2usize);
    buf_push<Int>[a](&mut v, 1);
    let x = buf_slice_mut_checked<Int>[pn](&mut v, 0usize, 1usize);
    let s = 0;
    for i in 0usize..v.len { let e = buf_get_ref_checked<Int>[pn](&v, i); s = s +% *e };
    let n = x.len;
    destroy[f] v;
    s
}
fn local() -> Int {
    let n = 1;
    let k = 0;
    let m = &mut n;
    let r = &k;
    for i in 0usize..2usize { r = &n };
    *m = 5;
    *r
}
fn main[a: Alloc, f: Free, pn: Panic]() -> Int {
    let s = view[a, f, pn]();
    s +% local()
}
