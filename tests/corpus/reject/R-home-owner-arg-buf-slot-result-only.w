// corpus.md §5.K.192 R-home-owner-arg-buf-slot-result-only ❌ W-Name: R-home-owner-arg-buf-slot with a callee that names the slot's region only in its result type, neither reading nor writing it
// Decision 1920's survivor `||` → `&&` after the signature's regions in `check_fn_call`'s `beyond`: R-home-owner-arg-buf-slot's `mk` also writes the region's allocator state, which kept it W-Name under the mutant; `nothing` names `p` in its result alone, so the mutant (the signature's regions counted only beside a read) accepted the call.
//~ ERROR W-Name @10
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::index_mut_checked as buf_mut_checked};
struct Node: forget copy { key: Int, hits: Int }
fn nothing(p: &mut Pool) -> Option<Gen[p] Node> { None<Gen[p] Node>() }
fn main[al: Alloc, pn: Panic]() -> Int {
    let v = buf_with_capacity<Pool>[al](4usize);
    buf_push<Pool>[al](&mut v, pool[al]());
    let r = nothing(buf_mut_checked<Pool>[pn](&mut v, 0usize));
    let old = buf_pop<Pool>(&mut v);
    match old { Some(x) => destroy x, None => () };
    destroy[al] v;
    0
}
