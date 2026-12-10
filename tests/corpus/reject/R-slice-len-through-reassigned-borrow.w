// corpus.md §5.K.30 R-slice-len-through-reassigned-borrow ❌ R-EntryFact: a fact on `pp.len` for `pp: &mut &Slice` dies when `*pp` is reassigned
// The length is read through the outer borrow, so it is a term behind it (`deref`): kills extend_path 595/601 mutants that drop that flag. Run unchecked, the new view is shorter.
//~ ERROR R-EntryFact @10
//~ UNCHECKED violation fact
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::slice as buf_slice};
use std::slice::{get as slice_get};
fn third(pp: &mut &Slice[heap] Int, o: &Slice[heap] Int) -> Int {
    if 3usize < pp.len {
        *pp = o;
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
