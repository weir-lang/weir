// corpus.md §5.K.194 R-mut-chksimd-select-operand-view-grown ❌ W-Type, R-Escape: `select_unpredictable(c, &*w, …)` whose third operand grows the buffer `w` views: besides the ill-typed operands, the held view depends on the reshaped `b` (decision 3887)
// Decision 3887's audit: `select_unpredictable` (and `add_proved` and kin, the same shape) checked no operand after the later ones ran; only an ill-typed program has one with a dependency, so the (rule, line) set was short by R-Escape. Static only.
//~ ERROR R-Escape @11
//~ ERROR W-Type @11
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
fn main[a: Alloc, f: Free]() -> Int {
    let b = buf_with_capacity<i32>[a](1usize);
    buf_push<i32>[a](&mut b, 1i32);
    if 1usize <= b.len {
        let w = buf_slice_mut<i32>(&mut b, 0usize, 1usize);
        let x = select_unpredictable(true, &*w, { buf_push<i32>[a](&mut b, 2i32); 1i32 });
        ()
    } else { () };
    destroy[f] b;
    0
}
