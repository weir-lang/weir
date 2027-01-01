// corpus.md §5.W.4 R-buf-replace-param-payload-borrow ❌ R-Loan: as R-buf-replace-payload-borrow, through an `&mut Buf` parameter, whose referent no loan lends
// The element range `buf_mut` lends of `*v` takes a loan of its own though `v` holds none (R-Loan clause 14), which `buf_replace`'s `{[i]}` ends. Before decision 5345 the range took no loan, so no write could end one; run unchecked, the read finds the slot `Empty`.
//~ ERROR R-Loan @12
//~ UNCHECKED violation shape
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_mut as buf_mut, Buf::replace_at as buf_replace};
enum Slot: forget { Full(Int), Empty }
fn first(v: &mut Buf<Slot>) -> Int {
    if 0usize < v.len {
        let p = buf_mut<Slot>(v, 0usize);
        let x = match &mut *p { Full(x) => x, Empty => { return 0 } };
        let o = buf_replace<Slot>(v, 0usize, Empty);
        *x
    } else { 0 }
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_new<Slot>[a]();
    buf_push<Slot>[a](&mut v, Full(1));
    let r = first(&mut v);
    destroy[f] v;
    r
}
