// corpus.md §5.W.4 R-buf-elem-mut-pop-replace ❌ R-Escape: `replace` through an `&mut` element borrow after `buf_pop` moved the element out
// `x` borrows slot 0 exclusively; the pop moves its box into `o` and ends `x`. Run unchecked, `replace` reads the moved-out slot and hands back a second owner of the popped box (natively a double free).
//~ ERROR R-Escape @12
//~ UNCHECKED violation raw
use std::buf::{Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::index_mut_checked as buf_mut_checked};
struct P: forget { n: Int }
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<Box[_] P>[a](1usize);
    buf_push<Box[_] P>[a](&mut v, new[a] P { n: 7 });
    let x = buf_mut_checked<Box[_] P>[p](&mut v, 0usize);
    let o = buf_pop<Box[_] P>(&mut v);
    let dup = replace(x, new[a] P { n: 9 });
    match o { Some(b) => { destroy b; }, None => {} };
    let r = dup.n;
    destroy dup;
    destroy[f] v;
    r
}
