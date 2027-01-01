// corpus.md §5.K.203 R-loan-slot-param-reassigned ❌ R-Loan: a callee that reassigns its index parameter before writing slot `[i]` through it writes some slot, not the one its caller passed, so the call ends an element loan of another slot
// (kills `src/check/driver.rs:2261:21: delete match arm ExprKind::Assign(place, _) | ExprKind::Borrow(Mutability::Mut, place) in Checker<'p>::check_fn_body`; decision 6255) As A-footprint-buf-replace, through `put`, which sets `i` to 0 before `buf_replace(v, i, x)`: its footprint names slot `[i]` only for a parameter the body never writes (R-Footprint clause 7, `Ctx::fixed_params`), so it writes `v`'s element storage whole and the call at 1 ends `e`'s loan of slot 0, which it overwrites. Without the reassignment the case is accepted.
//~ ERROR R-Loan @16
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_ref as buf_ref, Buf::replace_at as buf_replace};
fn put(v: &mut Buf<Int>[_], i: usize, x: Int) -> Int {
    i = 0usize;
    if i < v.len { buf_replace<Int>(v, i, x) } else { 0 }
}
fn main[a: Alloc, f: Free]() -> Int {
    let v = buf_with_capacity<Int>[a](2usize);
    buf_push<Int>[a](&mut v, 10);
    buf_push<Int>[a](&mut v, 20);
    let r = if 1usize < v.len {
        let e = buf_ref<Int>(&v, 0usize);
        let old = put(&mut v, 1usize, 7);
        *e +% old
    } else { 0 };
    destroy[f] v;
    r
}
