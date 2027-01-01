// corpus.md §5.W.4 R-buf-replace-payload-borrow ❌ R-Loan: a payload borrow into element 0, read after `buf_replace` writes that element's storage `Empty`
// `buf_replace` writes its `self`'s element storage only (footprint `{[i]}`, R-Footprint clauses 6, 8), which its activation ends every element loan of: `x`'s binder loan refines the one `buf_mut` lent. Before decision 5345 its footprint was empty, so the call ended no loan and the read was admitted; run unchecked, it reads the payload of a variant the slot no longer holds.
//~ ERROR R-Loan @14
//~ UNCHECKED violation shape
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_mut as buf_mut, Buf::replace_at as buf_replace};
enum Slot: forget { Full(Int), Empty }
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_new<Slot>[a]();
    buf_push<Slot>[a](&mut v, Full(1));
    let r = if 0usize < v.len {
        let p = buf_mut<Slot>(&mut v, 0usize);
        let x = match &mut *p { Full(x) => x, Empty => { destroy[f] v; return 0 } };
        let o = buf_replace<Slot>(&mut v, 0usize, Empty);
        *x
    } else { 0 };
    destroy[f] v;
    r
}
