// corpus.md §5.S.3 R-loan-hand-element-overlap ❌ R-Loan: `clear_all(&mut *e, q)` with `e` an element borrow and `q` a payload binder of `match &(*e).o`
// The neighbour of A-loan-hand-element-fields where the paths meet: the element range covers its fields (decision 1310). Unchecked, `clear_all` reads `*q` after the payload is gone.
//~ ERROR R-Loan @14
//~ UNCHECKED violation shape
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut as buf_mut};
enum E: forget copy { V(Int), N }
struct P: forget { o: E, d: Int }
fn clear_all(p: &mut P, q: &Int) -> Int { (*p).o = N; *q }
fn main[al: Alloc, fr: Free]() -> Int {
    let b: Buf<P>[_] = buf_with_capacity<P>[al](1usize);
    buf_push<P>[al](&mut b, P { o: V(1), d: 2 });
    let r = if 0usize < b.len {
        let e = buf_mut<P>(&mut b, 0usize);
        match &(*e).o { V(q) => clear_all(&mut *e, q), N => 0 }
    } else { 0 };
    destroy[fr] b;
    r
}
