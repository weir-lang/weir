// corpus.md §5.W.13 A-closure-returns-element ✅ W-ClosureBorrow × R-ShapeStable: a closure returns an element borrow of a captured `Buf`
// The result is tied to `v`'s shape in the enclosing code at each call.
//~ OUTCOME value 10
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref_checked as buf_ref_checked};
fn main[al: Alloc, f: Free, pn: Panic]() -> Int {
    let v = buf_with_capacity<Int>[al](2usize);
    buf_push<Int>[al](&mut v, 4);
    buf_push<Int>[al](&mut v, 6);
    let r = 0;
    if 2usize <= v.len {
        let at = |i: usize| -> &Int { buf_ref_checked<Int>[pn](&v, i) };
        let a = at(0usize);
        let b = at(1usize);
        r = *a +% *b;
    } else { () };
    destroy[f] v;
    r
}
