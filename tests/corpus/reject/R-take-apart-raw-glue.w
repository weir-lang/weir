// corpus.md §5.T R-take-apart-raw-glue ❌ W-Move clause 3: outside `unsafe`, a struct that holds a raw pointer and declares `drop` is not taken apart: its glue alone destroys what its storage holds, which no binder owns
// The three binders are `Ptr`, `usize` and `usize`, all `copy`: taking `Buf` apart would leave the two boxes in its storage to nobody (A-buf-boxes with `destroy[f] v` replaced; A-take-apart-raw-glue-unsafe does it inside `unsafe`).
//~ ERROR W-Move @16
//~ UNCHECKED violation explicit-drop
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf};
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
    match v { Buf(d, l, c) => () };
    s
}
