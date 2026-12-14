// corpus.md §5.T A-take-apart-raw-glue-unsafe ✅ W-Move clause 3: inside `unsafe`, a struct that holds a raw pointer and declares `drop` is taken apart, and destroying what its storage holds is that code's obligation, met here by hand as `Buf`'s glue would (value 3)
// R-take-apart-raw-glue is the same take-apart outside `unsafe`. Left undone, the end-of-run sweep reports the boxes as explicit-drop, typed the `unsafe` code's obligation (decision 65).
//~ OUTCOME value 3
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
    unsafe {
        match v { Buf(d, l, c) => {
            for i in 0usize..l { destroy_raw(ptr_offset(d, i)) };
            free_raw[f](d, c)
        } }
    };
    s
}
