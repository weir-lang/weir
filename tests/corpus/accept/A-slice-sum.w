// corpus.md §5.W.9 A-slice-sum ✅ a `&Slice` view of a `Buf` summed under `i < s.len`
// `buf_slice` lends elements 1..3 as a view; `s.len` is a fact term, so `slice_get` needs no `Panic`.
//~ OUTCOME value 5
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice as buf_slice};
use std::slice::{get as slice_get};
fn sum(s: &Slice[_] Int) -> Int {
    let i = 0usize;
    let t = 0;
    loop {
        if i < s.len {
            t = t +% slice_get<Int>(s, i);
            i = add_proved(i, 1usize);
        } else { break }
    };
    t
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](4usize);
    buf_push<Int>[a](&mut v, 1);
    buf_push<Int>[a](&mut v, 2);
    buf_push<Int>[a](&mut v, 3);
    let r = if 3usize <= v.len { sum(buf_slice<Int>(&v, 1usize, 3usize)) } else { 0 };
    destroy[f] v;
    r
}
