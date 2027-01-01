// corpus.md §5.S.4 A-loan-shared-in-loop-ends-outer-mut ✅ value 3: a shared borrow `&v` a `for` body and a `loop` body take ends the view `x = buf_slice_mut_checked(&mut v, …)` taken before them (R-Loan clause 14), which is not used again: nothing escapes the iterations (decision 7319)
// The reduction of `tests/native.rs`'s VIEWS (`let a = &mut ys[..]; …; for v in &ys { … }`). The view's loan is an element range's (`element_loan`), a node no loan site names, so `loan_nodes` made no dead generation for it before the loops; the body's `&v` ended it with a generation made in the iteration, which `x`, declared outside, then held, and the back edge reported `x` (R-Escape: "holds a borrow of `loan`, which ends with this loop iteration"). R-loan-shared-in-loop-ends-outer-mut is the neighbour where `x` is used after the loop.
//~ OUTCOME value 3
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut_checked as buf_slice_mut_checked, Buf::index_ref_checked as buf_get_ref_checked};
fn main[a: Alloc, f: Free, pn: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](2usize);
    buf_push<Int>[a](&mut v, 1);
    buf_push<Int>[a](&mut v, 2);
    let x = buf_slice_mut_checked<Int>[pn](&mut v, 0usize, 2usize);
    let s = 0;
    for i in 0usize..v.len { let e = buf_get_ref_checked<Int>[pn](&v, i); s = s +% *e };
    let j = 0usize;
    loop { if j < v.len { let w = &v; j = add_proved(j, 1usize) } else { break } };
    destroy[f] v;
    s
}
