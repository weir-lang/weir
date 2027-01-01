// corpus.md §5.K.203 R-footprint-raw-write-ptr-mut ❌ R-Loan × R-Footprint clause 7: a body writing through a borrow `ptr_mut` made writes raw storage no node stands for, which may be the element storage behind its `&mut Buf` parameter, so a call ends the caller's element loans
// `poke`'s footprint for `v` is `{[..]}` though `v` is never named: the pointer it is handed could point into `w`'s elements (here it does not, so the unchecked run is quiet). `e`, an element borrow of `w`, is read after the call.
//~ ERROR R-Loan @14
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref as buf_ref};
fn poke(v: &mut Buf<Int>, p: Ptr[heap] Int) -> Unit { unsafe { let r = ptr_mut(p); *r = 9 } }
fn main[al: Alloc, f: Free]() -> Int {
    let w = buf_new<Int>[al]();
    buf_push<Int>[al](&mut w, 1);
    let p = alloc_raw<Int>[al](1usize);
    unsafe { ptr_write(p, 0); };
    let n = if 0usize < w.len {
        let e = buf_ref<Int>(&w, 0usize);
        poke(&mut w, p);
        *e
    } else { 0 };
    unsafe { let x = ptr_read(p); free_raw[f](p, 1usize); };
    destroy[f] w;
    n
}
