// corpus.md §5.W.4 A-buf-get-checked-panics ✅ R-PanicSite
// `buf_get_checked` performs `panic` on an index past `len`, and under the root's `Panic` the run halts.
//~ OUTCOME halt "index out of bounds: the len is 1 but the index is 3"
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_checked as buf_get_checked};
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut v, 10);
    let r = buf_get_checked<Int>[p](&v, 3usize);
    destroy[f] v;
    r
}
