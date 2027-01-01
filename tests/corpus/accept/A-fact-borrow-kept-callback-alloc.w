// corpus.md §5.W.3 A-fact-borrow-kept-callback-alloc ✅ R-EntryFact: `len` read through a borrowed `Buf` keeps its fact across a callback call and an allocating `buf_push` on another buffer
// The loops are what `for x in v` elaborates to: `e = v.len` is read once. The callback parameter and the `Alloc`/`Free` capabilities write nothing `v` reaches (the caller handed them as distinct storage), and `buf_push`'s footprint is `out`'s, so `i < v.len` holds at each `buf_get` (decision 629).
//~ OUTCOME value 14
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get};
fn total(v: &Buf<Int>, f: fn(Int) -> Int) -> Int {
    let s = 0;
    let i = 0usize;
    let e = v.len;
    loop {
        if i < e {
            let x = buf_get<Int>(v, i);
            s = s +% f(x);
            i = i +% 1usize
        } else { break }
    };
    s
}
fn copy_all[a: Alloc](v: &Buf<Int>) -> Buf<Int> {
    let out = buf_with_capacity<Int>[a](v.len);
    let i = 0usize;
    let e = v.len;
    loop {
        if i < e {
            buf_push<Int>[a](&mut out, buf_get<Int>(v, i));
            i = i +% 1usize
        } else { break }
    };
    out
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](2usize);
    buf_push<Int>[a](&mut v, 3);
    buf_push<Int>[a](&mut v, 4);
    let w = copy_all[a](&v);
    let t = total(&w, |x: Int| -> Int { x *% 2 });
    destroy[f] w;
    destroy[f] v;
    t
}
