// corpus.md §5.W.13 R-closure-element-after-push ❌ R-Escape: an element borrow a closure returned, read after a push that may move the storage
// The call tied the result to `v`'s shape, which the push retires; run unchecked, the push reallocates.
//~ ERROR R-Escape @12
//~ UNCHECKED violation raw
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref_checked as buf_ref_checked};
fn main[al: Alloc, f: Free, pn: Panic]() -> Int {
    let v = buf_with_capacity<Int>[al](1usize);
    buf_push<Int>[al](&mut v, 4);
    let first = || -> &Int { buf_ref_checked<Int>[pn](&v, 0usize) };
    let e = first();
    buf_push<Int>[al](&mut v, 5);
    let r = *e;
    destroy[f] v;
    r
}
