// corpus.md §5.W.4 R-buf-elem-write-whole-payload ❌ R-Loan: a borrow into the payload of a lent element dies when the whole element is written through the lending borrow
// `x` points into `Some`'s payload inside the element `p` borrows; `*p = Link { next: None }` replaces that variant, so reading `*x` after it is R-Loan (the write ended the loan `x` holds), though `p` itself keeps its borrow of the element (decision 4464). Shape monitor.
//~ ERROR R-Loan @12
//~ UNCHECKED violation shape
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_mut as buf_mut};
struct Link: forget copy { next: Option<usize> }
fn set(v: &mut Buf<Link>, i: usize) -> usize {
    if i < v.len {
        let p = buf_mut<Link>(v, i);
        match &(*p).next {
            Some(x) => { *p = Link { next: None<usize>() };
                *x },
            None => 0usize,
        }
    } else { 0usize }
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_new<Link>[a]();
    buf_push<Link>[a](&mut v, Link { next: Some<usize>(1usize) });
    let r = set(&mut v, 0usize);
    destroy[f] v;
    wrap<usize, Int>(r)
}
