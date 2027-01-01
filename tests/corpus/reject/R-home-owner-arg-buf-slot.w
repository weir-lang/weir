// corpus.md §5.D.1 R-home-owner-arg-buf-slot ❌ W-Name: an owner in a `Buf` slot, lent to a callee whose result is in its region, names no binder
// `mk(p: &mut Pool) -> Gen[p] Node` given `buf_mut_checked(&mut v, 0)`: no binder owns the slot's region, so the call gave `p` a fresh region and `g: Gen[p#1] Node` outlived `buf_pop` and `destroy old` (region-liveness monitor). An owner argument for a region the callee uses names it as a built-in's owner operand does, else W-Name (decision 677).
//~ ERROR W-Name @11
//~ UNCHECKED violation region-liveness
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::index_mut_checked as buf_mut_checked};
struct Node: forget copy { key: Int, hits: Int }
fn mk(p: &mut Pool) -> Gen[p] Node { gen_new(*p, Node { key: 3, hits: 0 }) }
fn main[al: Alloc, pn: Panic]() -> Int {
    let v = buf_with_capacity<Pool>[al](4usize);
    buf_push<Pool>[al](&mut v, pool[al]());
    let g = mk(buf_mut_checked<Pool>[pn](&mut v, 0usize));
    let old = buf_pop<Pool>(&mut v);
    match old { Some(x) => destroy x, None => () };
    let r = (*[pn] g).key;
    destroy[al] v;
    r
}
