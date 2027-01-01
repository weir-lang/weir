// corpus.md §5.D.1 R-identity-owner-brand-lent-slot ❌ W-Name: a `Buf` slot's pool, lent through `buf_mut_checked`, to `mk<r: region>(p: &mut Pool[r; Node]) -> Gen[r] Node`, the slot then popped and destroyed before the handle is read
// Decision 13019: R-home-owner-arg-buf-slot's route with a branded callee. Unchecked, the handle is used after its pool was released.
//~ ERROR W-Name @11
//~ UNCHECKED violation region-liveness
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::index_mut_checked as buf_mut_checked};
struct Node: forget copy { key: Int, hits: Int }
fn mk<r: region>(p: &mut Pool[r; Node]) -> Gen[r] Node { gen_new(*p, Node { key: 3, hits: 0 }) }
fn main[al: Alloc, pn: Panic]() -> Int {
    let v = buf_with_capacity<Pool[Node]>[al](4usize);
    buf_push<Pool[Node]>[al](&mut v, pool[al]());
    let g = mk(buf_mut_checked<Pool[Node]>[pn](&mut v, 0usize));
    let old = buf_pop<Pool[Node]>(&mut v);
    match old { Some(x) => destroy x, None => () };
    let r = (*[pn] g).key;
    destroy[al] v;
    r
}
