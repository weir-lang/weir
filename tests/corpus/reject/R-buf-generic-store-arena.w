// corpus.md §5.W.4 R-buf-generic-store-arena ❌ R-TypeBound: a generic caller of `buf_push_within_capacity` inherits its raw store
// `put`'s undeclared `T` reaches `buf_push_within_capacity`'s, so `put` writes it into raw storage in its `r`: its call in arena `a` with a heap box is checked against `Free[a]` (decision 618).
//~ ERROR R-TypeBound @15
//~ UNCHECKED violation ambient
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push_within_capacity as buf_push_within_capacity};
struct P: forget { n: Int }
fn put<T, r: region>(v: &mut Buf<T>[r], x: T) -> Unit requires v.len < v.cap {
    buf_push_within_capacity<T>(v, x)
}
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    let r = with a {
        let v = buf_with_capacity<Box[heap] P>[a.alloc](2usize);
        let bx = new[al] P { n: 7 };
        if v.len < v.cap { put<Box[heap] P>(&mut v, bx) } else { destroy bx };
        let n = v.len;
        destroy v;
        n
    };
    destroy a;
    wrap<usize, Int>(r)
}
