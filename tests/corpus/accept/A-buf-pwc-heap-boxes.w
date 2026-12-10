// corpus.md §5.W.4 A-buf-pwc-heap-boxes ✅ R-TypeBound: `buf_push_within_capacity` and `buf_replace` of heap boxes and a heap `Buf` into heap `Buf`s
// Raw storage in `heap` reclaims a `Box[heap] P` and a `Buf<u8>[heap]` with its own `Free[heap]`; an arena `Buf<Box[heap] P>` that never receives a box is not an error (decision 618).
//~ OUTCOME value 2
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push_within_capacity as buf_push_within_capacity, Buf::replace_at as buf_replace};
struct P: forget { n: Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let v = buf_with_capacity<Box[heap] P>[al](2usize);
    let b1 = new[al] P { n: 7 };
    if v.len < v.cap { buf_push_within_capacity<Box[heap] P>(&mut v, b1) } else { destroy b1 };
    let b2 = new[al] P { n: 8 };
    if 0usize < v.len { let o = buf_replace<Box[heap] P>(&mut v, 0usize, b2); destroy o } else { destroy b2 };
    let w = buf_with_capacity<Buf<u8>[heap]>[al](2usize);
    let inner = buf_with_capacity<u8>[al](1usize);
    if w.len < w.cap { buf_push_within_capacity<Buf<u8>[heap]>(&mut w, inner) } else { destroy[fr] inner };
    let a = arena[al]();
    with a {
        let e = buf_with_capacity<Box[heap] P>[a.alloc](1usize);
        destroy e;
    };
    destroy a;
    let n = v.len +% w.len;
    destroy[fr] w;
    destroy[fr] v;
    wrap<usize, Int>(n)
}
