// corpus.md §5.T R-payload-mut-sibling-stored ❌ R-Loan, R-ShapeStable: as A-payload-callback-mut, but the callee is also handed `&*k`, a borrow of the same payload, and stores it through `v`, so `*m` holds a borrow into its own payload
// The boundary of decision 911: the variant node `v` depends on is left out of the call's write-back only where `v` alone hands it; here `&*k` hands it too, and `stash` stores it into `*v`. Unchecked, `main` reads that borrow after the slot changed variant. `v` and `&*k` reach distinct fields of one element and `*m`'s elements are outer storage, so neither handing (R-Loan) nor the store (R-Store) is refused since decision 5340: the shapes are. In `main`, `buf_replace` of slot 0 ends the loan `r` holds through `s`, an element borrow of that slot (R-Footprint clauses 6, 8, decision 5345), which an ended loan reports before the lost element.
//~ ERROR R-ShapeStable @9
//~ ERROR R-Loan @26
//~ UNCHECKED violation shape
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref as buf_ref, Buf::index_mut as buf_mut, Buf::replace_at as buf_replace};
enum Slot<K, V>: destruct { Full(K, V), Empty }
fn stash(d: &mut &Int, s: &Int) -> Unit { *d = s; }
fn link(m: &mut Buf<Slot<Int, &Int>>[_]) -> Unit {
    if 0usize < m.len {
        let s = buf_mut<Slot<Int, &Int>>(m, 0usize);
        match &mut *s { Full(k, v) => stash(v, &*k), Empty => () }
    } else { () }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 7;
    let b: Buf<Slot<Int, &Int>>[_] = buf_with_capacity<Slot<Int, &Int>>[al](1usize);
    buf_push<Slot<Int, &Int>>[al](&mut b, Full<Int, &Int>(1, &z));
    link(&mut b);
    let rb = &b;
    let r = if 0usize < rb.len {
        let s = buf_ref<Slot<Int, &Int>>(rb, 0usize);
        match &*s { Full(k, v) => *v, Empty => &z }
    } else { &z };
    let o = if 0usize < b.len { buf_replace<Slot<Int, &Int>>(&mut b, 0usize, Empty<Int, &Int>()) } else { Empty<Int, &Int>() };
    let x = *r;
    destroy o;
    destroy[fr] b;
    x
}
