// corpus.md §5.W.4 A-buf-replace-after-borrow ✅ R-Footprint clauses 6, 8: `buf_replace` writes element storage only, one slot (`{[i]}`), so `v.len`'s facts hold across it, and an element borrow last read before it is no conflict
// The loop writes every slot under `i < v.len`, which each replace keeps; the payload `x` is read before the replace ends its loan. `two` lends two elements the facts keep apart through its `&mut` parameter, each range a loan of its own (R-Loan clause 14), writes both, then replaces slot 0 once neither is used (decision 5345).
//~ OUTCOME value 33
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_mut as buf_mut, Buf::replace_at as buf_replace};
enum Slot: forget { Full(Int), Empty }
fn two(v: &mut Buf<Int>) -> Int {
    if 1usize < v.len {
        let p = buf_mut<Int>(v, 0usize);
        let q = buf_mut<Int>(v, 1usize);
        *p = 20;
        *q = 3;
        let s = *p +% *q;
        let o = buf_replace<Int>(v, 0usize, s);
        o
    } else { 0 }
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_new<Slot>[a]();
    buf_push<Slot>[a](&mut v, Full(1));
    buf_push<Slot>[a](&mut v, Full(2));
    for i in 0usize..v.len { let o = buf_replace<Slot>(&mut v, i, Full(5)); };
    let r = if 0usize < v.len {
        let p = buf_mut<Slot>(&mut v, 0usize);
        let x = match &mut *p { Full(x) => *x, Empty => 0 };
        let o = buf_replace<Slot>(&mut v, 0usize, Empty);
        x
    } else { 0 };
    let w = buf_new<Int>[a]();
    buf_push<Int>[a](&mut w, 1);
    buf_push<Int>[a](&mut w, 2);
    let t = two(&mut w);
    let u = if 0usize < w.len { buf_replace<Int>(&mut w, 0usize, 0) } else { 0 };
    destroy[f] v;
    destroy[f] w;
    r +% t +% u -% 15
}
