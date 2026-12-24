// corpus.md §5.K.33 A-element-mut-closure-write-beside-mono ✅ value 11: the hand-monomorphised A-element-mut-closure-write-beside
//~ OUTCOME value 11
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
fn bmut<r: region>(v: &mut Buf<&mut Int>[r], i: usize) -> &mut {v[i]} &mut Int requires i < v.len {
    unsafe { ptr_mut(ptr_offset(v.data, i)) }
}
fn bmc<r: region>[p: Panic](v: &mut Buf<&mut Int>[r], i: usize) -> &mut {v[i]} &mut Int {
    if i < v.len { bmut(&mut *v, i) } else { p.panic("index out of bounds") }
}
fn main[a: Alloc, f: Free, pn: Panic]() -> Int {
    let p = 1;
    let q = 2;
    let v = buf_with_capacity<&mut Int>[a](2usize);
    buf_push<&mut Int>[a](&mut v, &mut p);
    buf_push<&mut Int>[a](&mut v, &mut q);
    let x = bmc[pn](&mut v, 0usize);
    let y = bmc[pn](&mut v, 1usize);
    let c = || -> Unit { **x = 5; };
    c();
    **y = 6;
    destroy[f] v;
    p +% q
}
