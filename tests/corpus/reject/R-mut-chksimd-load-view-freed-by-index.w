// corpus.md §5.K.194 R-mut-chksimd-load-view-freed-by-index ❌ R-Escape: `simd_load`'s index operand destroys the buffer its view operand, evaluated first, borrows; unchecked, the load reads freed storage (decision 3887)
// Decision 3887's hole: `check_simd_op` held the view while the index ran but checked what it depends on only as it was evaluated, never after the later operands, as a call does. Also kills decision 3886's survivors `i + 1 < args.len()` → `==` and → `>` in `check_simd_op` (as of 5b904ecd), which stop holding the view.
//~ ERROR R-Escape @11
//~ UNCHECKED violation raw
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice_mut as buf_slice_mut};
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let b = buf_with_capacity<i32>[a](4usize);
    buf_push<i32>[a](&mut b, 1i32);
    if 1usize <= b.len {
        let w = buf_slice_mut<i32>(&mut b, 0usize, 1usize);
        let v = simd_load<Simd[1] i32>[p](&*w, { destroy[f] b; 0usize });
        from<i32, Int>(simd_reduce_add(v))
    } else { destroy[f] b; 0 }
}
