// corpus.md §5.W.5 R-footprint-element-term ❌ R-EntryFact, R-Loan: a fact on a field read through an element borrow dies at a call that may write the element storage
// Hole, found by review: `buf_replace`'s footprint was empty (element storage is no field), so the fact `e.x < 9` on the element `e` borrows survived the call that overwrote that element. Element storage behind a handed `&mut` now forgets every term read through a borrow into the handed storage. Since decision 5345 the call's footprint `{[i]}` also ends the loan `e` holds, slot 0 being the one it writes (R-Loan).
//~ ERROR R-Loan @17
//~ ERROR R-EntryFact @17
//~ UNCHECKED violation fact
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref, Buf::replace_at as buf_replace};
struct P: forget { x: usize }
fn small(i: usize, k: usize) -> usize requires i < 9usize { i }
fn main[a: Alloc, f: Free]() -> usize {
    let v = buf_with_capacity<P>[a](1usize);
    buf_push<P>[a](&mut v, P { x: 5usize });
    let r = if 0usize < v.len {
        let e = buf_ref<P>(&v, 0usize);
        if e.x < 9usize {
            let np = P { x: 100usize };
            let old = buf_replace<P>(&mut v, 0usize, np);
            small(e.x, old.x)
        } else { 0usize }
    } else { 0usize };
    destroy[f] v;
    r
}
