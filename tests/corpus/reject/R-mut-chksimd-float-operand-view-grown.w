// corpus.md §5.K.194 R-mut-chksimd-float-operand-view-grown ❌ W-Type, R-Escape: `fadd(&*w, …)` whose second operand grows the buffer `w` views: besides the ill-typed operand, the held view depends on the reshaped `b` (decision 3887)
// Decision 3887's audit (MutCheckRest's reproducer): `check_float_op` held its operands but never checked them after the later ones ran; only an ill-typed program holds anything there, so the (rule, line) set was short by R-Escape, as a call `g(&*w, …)` reports it. Static only.
//~ ERROR R-Escape @11
//~ ERROR W-Type @11
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
fn main[a: Alloc, f: Free]() -> Int {
    let b = buf_with_capacity<f64>[a](1usize);
    buf_push<f64>[a](&mut b, 1.0);
    if 1usize <= b.len {
        let w = buf_slice_mut<f64>(&mut b, 0usize, 1usize);
        let x = fadd(&*w, { buf_push<f64>[a](&mut b, 2.0); 1.0 });
        ()
    } else { () };
    destroy[f] b;
    0
}
