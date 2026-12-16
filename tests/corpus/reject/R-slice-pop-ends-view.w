// corpus.md §5.W.9 R-slice-pop-ends-view ❌ R-Escape: a view read after `buf_pop` shrank the buffer under it
// The view `s` of slots `0..2` depends on the buffer's shape (R-ShapeStable clause 7), which the pop's `{len}` retires; run unchecked, slot 1 was moved out and `slice_ref` borrows it uninitialised.
//~ ERROR R-Escape @14
//~ UNCHECKED violation raw
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::slice_checked as buf_slice_checked};
use std::slice::{index_ref as slice_ref};
struct P: forget { n: Int }
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<P>[a](2usize);
    buf_push<P>[a](&mut v, P { n: 7 });
    buf_push<P>[a](&mut v, P { n: 8 });
    let s = buf_slice_checked<P>[p](&v, 0usize, 2usize);
    let o = buf_pop<P>(&mut v);
    let r = if 1usize < s.len { let e = slice_ref<P>(s, 1usize); e.n } else { 0 };
    destroy[f] v;
    r
}
