// corpus.md §5.S.4 A-loan-mut-in-loop-ends-outer-view ✅ value 1: an `&mut v` a `for` body takes ends the view `x` taken before the loop, which is not used again (decision 7319)
// A-loan-shared-in-loop-ends-outer-mut's cause without two-way exclusivity: the `&mut` ends the view's element-range loan (R-Loan clause 15) with a dead generation the iteration made, so the back edge reported `x` (R-Escape) at `bd8dc47bf` and master `029b148726` too.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut_checked as buf_slice_mut_checked};
fn main[a: Alloc, f: Free, pn: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](2usize);
    buf_push<Int>[a](&mut v, 1);
    let x = buf_slice_mut_checked<Int>[pn](&mut v, 0usize, 1usize);
    let s = 0;
    for i in 0usize..2usize { let m = &mut v; s = 1 };
    destroy[f] v;
    s
}
