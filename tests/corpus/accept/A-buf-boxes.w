// corpus.md §5.W.4 A-buf-boxes ✅ R-TypeBound: a `Buf` of boxes
// `buf_*` never destroy their `T`, so their undeclared `drops` bounds admit `Box[_] P`; the `Buf`'s glue frees the boxes left through its own `Free[home]`.
//~ OUTCOME value 3
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop};
struct P: forget { x: Int }
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Box[_] P>[a](0usize);
    buf_push<Box[_] P>[a](&mut v, new[a] P { x: 1 });
    buf_push<Box[_] P>[a](&mut v, new[a] P { x: 2 });
    buf_push<Box[_] P>[a](&mut v, new[a] P { x: 3 });
    let s = match buf_pop<Box[_] P>(&mut v) {
        Some(b) => { let x = b.x; destroy b; x },
        None => 0
    };
    destroy[f] v;
    s
}
