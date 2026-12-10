// corpus.md §5.K.30 A-slice-len-through-borrow ✅ R-EntryFact: a fact on `pp.len` for `pp: &mut &Slice` discharges `slice_get(*pp, 2)`
// `pp.len` and `(*pp).len` are one term.
//~ OUTCOME value 3
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice as buf_slice};
use std::slice::{get as slice_get};
fn third(pp: &mut &Slice[heap] Int, o: &Slice[heap] Int) -> Int {
    if 3usize < pp.len {
        slice_get<Int>(*pp, 2usize)
    } else { 0 }
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](4usize);
    buf_push<Int>[a](&mut v, 1);
    buf_push<Int>[a](&mut v, 2);
    buf_push<Int>[a](&mut v, 3);
    buf_push<Int>[a](&mut v, 4);
    let r = if 4usize <= v.len {
        let long = buf_slice<Int>(&v, 0usize, 4usize);
        let short = buf_slice<Int>(&v, 0usize, 1usize);
        let p = long;
        third(&mut p, short)
    } else { 0 };
    destroy[f] v;
    r
}
