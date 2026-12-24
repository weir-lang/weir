// corpus.md §5.K.184 A-store-referent-type-apart-view ✅ R-Store clause 4: a cursor over a byte view, with a `Buf` of integers, takes a linear token's borrow beside itself and stores none
// What a view and raw storage hold is their elements: `&Slice u8` points at bytes and a `Buf<u32>` holds no borrow, so neither can keep a `&Open`, whose value the caller then consumes.
//~ OUTCOME value 1
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push};
struct Open: linear {}
struct Cur: destruct { src: &Slice u8, kinds: Buf<u32> }
fn recast[al: Alloc](p: &mut Cur, o: &Open) -> Unit { buf_push<u32>[al](&mut (*p).kinds, 2u32) }
fn go[al: Alloc](p: &mut Cur) -> Unit {
    let o = Open {};
    recast[al](p, &o);
    discard o
}
fn main[al: Alloc, fr: Free]() -> usize {
    let b: Array[2] u8 = array_repeat(1u8, 2);
    let p = Cur { src: array_view(&b), kinds: buf_new<u32>[al]() };
    go[al](&mut p);
    let n = p.kinds.len;
    destroy[fr] p;
    n
}
