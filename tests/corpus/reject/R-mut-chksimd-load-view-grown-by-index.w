// corpus.md §5.K.194 R-mut-chksimd-load-view-grown-by-index ❌ R-Escape: `simd_load`'s index operand pushes onto the full buffer its view operand borrows, which moves its elements; unchecked, the load reads the moved-from block (decision 3887)
// Decision 3887's hole: a later operand that reshapes what a held view borrows is reported as at a call, once every operand has run.
//~ ERROR R-Escape @11
//~ UNCHECKED violation raw
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let b = buf_with_capacity<i32>[a](1usize);
    buf_push<i32>[a](&mut b, 1i32);
    let r = if 1usize <= b.len {
        let w = buf_slice_mut<i32>(&mut b, 0usize, 1usize);
        let v = simd_load<Simd[1] i32>[p](&*w, { buf_push<i32>[a](&mut b, 2i32); 0usize });
        from<i32, Int>(simd_reduce_add(v))
    } else { 0 };
    destroy[f] b;
    r
}
