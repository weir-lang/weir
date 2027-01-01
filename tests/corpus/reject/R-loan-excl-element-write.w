// corpus.md §5.S.2 R-loan-excl-element-write ❌ R-Loan `x = buf_mut(&mut v, 0); s = &v; *x = 5;` then a read through `s`
// The element range `buf_mut` lends has its own exclusive loan; a write through it ends every loan of an overlapping place, `&v` among them (decision 644). Static only.
//~ ERROR R-Loan @12
//~ ERROR R-Loan @13
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_mut as buf_mut};
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut v, 1);
    let r = if 0usize < v.len {
        let x = buf_mut<Int>(&mut v, 0usize);
        let s = &v;
        *x = 5;
        if 0usize < s.len { buf_get<Int>(s, 0usize) } else { 0 }
    } else { 0 };
    destroy[f] v;
    r
}
