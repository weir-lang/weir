// corpus.md §5.S.3 R-loan-hand-element-beside-buffer ❌ R-Loan, R-Escape: `wipe(&mut b, q)` with `q` a payload binder of an element of `b`: the element range and the buffer it lends from are no one place, so they meet by storage
// Place paths stop at an element range: one lent from `b` and `b` itself lie in different storage nodes, compared as before (decision 1310). Unchecked, `wipe` stores `N` over the element's payload and reads `*q`.
//~ ERROR R-Escape @18
//~ ERROR R-Loan @18
//~ UNCHECKED violation shape
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut as buf_mut};
enum E: forget copy { V(Int), N }
struct P: forget { o: E, d: Int }
fn wipe(b: &mut Buf<P>[_], q: &Int) -> Int {
    if 0usize < b.len { let e = buf_mut<P>(b, 0usize); (*e).o = N; } else { () };
    *q
}
fn main[al: Alloc, fr: Free]() -> Int {
    let b: Buf<P>[_] = buf_with_capacity<P>[al](1usize);
    buf_push<P>[al](&mut b, P { o: V(1), d: 2 });
    let r = if 0usize < b.len {
        let e = buf_mut<P>(&mut b, 0usize);
        match &(*e).o { V(q) => wipe(&mut b, q), N => 0 }
    } else { 0 };
    destroy[fr] b;
    r
}
