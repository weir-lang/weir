// corpus.md §5.K.192 R-home-owner-arg-buf-slot-allocator-write ❌ W-Name: R-home-owner-arg-buf-slot with a callee that names the slot's region only by allocating in it
// Decision 1920's survivors in `check_fn_call`'s `beyond` (`||` → `&&` after the reads and after the writes, `s.region() == Some(r)` → `!=`): `fill` writes the allocator state of `p`'s region, so the fresh region the unbranded argument opens is named beyond the parameter, as a result in it is (decision 677). Under each mutant the write was not counted and the call was accepted.
//~ ERROR W-Name @10
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::index_mut_checked as buf_mut_checked};
struct Node: forget copy { key: Int, hits: Int }
fn fill(p: &mut Pool) -> Int { let g = gen_new(*p, Node { key: 3, hits: 0 }); 0 }
fn main[al: Alloc, pn: Panic]() -> Int {
    let v = buf_with_capacity<Pool>[al](4usize);
    buf_push<Pool>[al](&mut v, pool[al]());
    let r = fill(buf_mut_checked<Pool>[pn](&mut v, 0usize));
    let old = buf_pop<Pool>(&mut v);
    match old { Some(x) => destroy x, None => () };
    destroy[al] v;
    0
}
