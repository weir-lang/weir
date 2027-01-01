// corpus.md §5.K.33 A-element-mut-closure-write-beside ✅ value 11: a closure writing through element 0 of a `Buf<&mut Int>` ends no loan of element 1: `**x` lands one dereference past `x`'s element, and `y` is another element (R-Store clause 9; decision 16262). Was R-Loan
//~ OUTCOME value 11
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut_checked as buf_mut_checked};
fn main[a: Alloc, f: Free, pn: Panic]() -> Int {
    let p = 1;
    let q = 2;
    let v = buf_with_capacity<&mut Int>[a](2usize);
    buf_push<&mut Int>[a](&mut v, &mut p);
    buf_push<&mut Int>[a](&mut v, &mut q);
    let x = buf_mut_checked<&mut Int>[pn](&mut v, 0usize);
    let y = buf_mut_checked<&mut Int>[pn](&mut v, 1usize);
    let c = || -> Unit { **x = 5; };
    c();
    **y = 6;
    destroy[f] v;
    p +% q
}
