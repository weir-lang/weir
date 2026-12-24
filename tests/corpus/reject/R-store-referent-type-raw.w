// corpus.md §5.K.184 R-store-referent-type-raw ❌ R-Store clause 4: the boundary of A-store-referent-type-apart, the slot an element of raw storage
// What a `Buf<&Bool>` holds is what its `Ptr`'s elements hold.
//~ ERROR R-Store @11
//~ UNCHECKED violation borrow-liveness
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push};
struct Tok: forget { b: Bool, x: Int }
struct P: destruct { v: Buf<&Bool>, n: Int }
fn touch[al: Alloc](p: &mut P, t: &Tok) -> Unit { buf_push<&Bool>[al](&mut (*p).v, &(*t).b) }
fn go[al: Alloc](p: &mut P) -> Unit {
    let t = Tok { b: false, x: 4 };
    touch[al](p, &t);
}
fn main[al: Alloc, fr: Free]() -> Int {
    let p = P { v: buf_new<&Bool>[al](), n: 0 };
    go[al](&mut p);
    let q = unsafe { ptr_ref(p.v.data) };
    let r = if **q { 1 } else { 0 };
    destroy[fr] p;
    r
}
