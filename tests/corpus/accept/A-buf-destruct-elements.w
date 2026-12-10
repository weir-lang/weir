// corpus.md §5.W.4 A-buf-destruct-elements ✅ R-UnsafeScope
// Elements with drop glue move to the new storage when `buf_push` grows it, `buf_pop` hands one out, and destroying the `Buf` runs the glue of the rest.
//~ OUTCOME value 3
//~ TRACE d, d, d
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
struct D: destruct { x: Int } drop { event("d") }
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<D>[a](0usize);
    buf_push<D>[a](&mut v, D { x: 1 });
    buf_push<D>[a](&mut v, D { x: 2 });
    buf_push<D>[a](&mut v, D { x: 3 });
    let s = match buf_pop<D>(&mut v) {
        Some(d) => { let x = d.x; destroy d; x },
        None => 0
    };
    destroy[f] v;
    s
}
