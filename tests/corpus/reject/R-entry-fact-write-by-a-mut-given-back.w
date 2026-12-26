// corpus.md §5.K.33 R-entry-fact-write-by-a-mut-given-back ❌ R-EntryFact: a call that answers with the `&mut` of a buffer it was handed may give that back, so no fact read through the borrow it was made of holds from there on
// The self-hosted checker took such an answer for a borrow of an element, which no fact names, and what is written by it in a struct handed to a function, or by its name in a built-in, was told nowhere (decision 16611).
//~ ERROR R-EntryFact @16
//~ ERROR R-EntryFact @24
//~ UNCHECKED violation fact
use std::buf::{Buf, Buf::from_slice as buf_from, Buf::clear as buf_clear};
struct W: forget { f: &mut Buf<Int>[heap] }
fn at(v: &Buf<Int>[_], i: usize) -> usize requires i < v.len { i }
fn pass(v: &mut Buf<Int>[heap]) -> &mut Buf<Int>[heap] { v }
fn clears[fr: Free[heap]](w: W) -> Unit { buf_clear<Int>[fr](w.f) }
fn by_struct[fr: Free[heap]](v: &mut Buf<Int>[heap], i: usize) -> usize {
    let c = &mut *v;
    if i < c.len {
        let d = pass(&mut *c);
        clears[fr](W { f: d });
        at(&*c, i)
    } else { 0usize }
}
fn by_name(v: &mut Buf<Int>[heap], e: &mut Buf<Int>[heap], i: usize) -> usize {
    let c = &mut *v;
    if i < c.len {
        let d = pass(&mut *c);
        swap(d, e);
        at(&*c, i)
    } else { 0usize }
}
fn main[al: Alloc, fr: Free]() -> usize {
    let xs = [1, 2, 3];
    let a = buf_from<Int>[al](array_view(&xs));
    let b = buf_from<Int>[al](array_view(&xs));
    let n = by_struct[fr](&mut b, 2usize) +% by_name(&mut a, &mut b, 2usize);
    destroy[fr] a;
    destroy[fr] b;
    n
}
