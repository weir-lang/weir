// corpus.md §5.W.5 A-footprint-element-term-other ✅ R-Footprint: a fact on a field read through an element borrow survives a write to another buffer's elements
// `buf_replace(&mut w, …)` may write `w`'s element storage only, which `e` does not borrow, so `e.x < 9` survives it while `v.len`'s fact survives `buf_replace(&mut v, …)`'s empty footprint. Value 5.
//~ OUTCOME value 5
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref, Buf::replace_at as buf_replace};
struct P: forget { x: usize }
fn small(i: usize, k: usize) -> usize requires i < 9usize { i }
fn main[a: Alloc, f: Free]() -> usize {
    let v = buf_with_capacity<P>[a](1usize);
    let w = buf_with_capacity<P>[a](1usize);
    buf_push<P>[a](&mut v, P { x: 5usize });
    buf_push<P>[a](&mut w, P { x: 6usize });
    let r = if 0usize < v.len {
        if 0usize < w.len {
            let e = buf_ref<P>(&v, 0usize);
            if e.x < 9usize {
                let np = P { x: 100usize };
                let old = buf_replace<P>(&mut w, 0usize, np);
                small(e.x, old.x)
            } else { 0usize }
        } else { 0usize }
    } else { 0usize };
    destroy[f] v;
    destroy[f] w;
    r
}
