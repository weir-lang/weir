// corpus.md §5.K.198 R-store-held-borrow-generic-ptr ❌ R-Store: A-store-held-borrow-generic-ptr over `Buf<&mut &Int>`: the storage behind the element is typed `&mut &Int`, whose pointee holds a borrow, so the call storing `&y` there stores a block local into what outlives the call (R-Store clauses 6 and 13; decision 5080)
// Unchecked, `main` reads `*x` after `f`'s `y` has ended.
//~ ERROR R-Store @10
//~ UNCHECKED violation borrow-liveness
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut_checked as buf_mut};
fn put(p: &mut &Int, q: &Int) -> Unit { *p = q }
fn f[pa: Panic](v: &mut Buf<&mut &Int>) -> Int {
    let r = buf_mut<&mut &Int>[pa](v, 0usize);
    let y = 5;
    put(&mut **r, &y);
    0
}
fn main[a: Alloc, fr: Free, pa: Panic]() -> Int {
    let z = 1;
    let x = &z;
    let v = buf_with_capacity<&mut &Int>[a](1usize);
    buf_push<&mut &Int>[a](&mut v, &mut x);
    f[pa](&mut v);
    destroy[fr] v;
    *x
}
