// corpus.md §5.W.3 R-entry-fact-payload-callback-own ❌ R-EntryFact: as A-entry-fact-payload-callback-for, but the fact is on a field of the payload itself, read through the binder the callback writes through
// The boundary of decision 912: a write through a payload binder of an element borrow lies in element storage, which still forgets every term read through an element borrow, `v.len` among them. Unchecked, the callback empties `v` and `get`'s entry fact fails.
//~ ERROR R-EntryFact @12
//~ UNCHECKED violation fact
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut as buf_mut};
struct V: forget { len: usize }
enum Slot: forget { Full(V), Empty }
fn get(v: &V, i: usize) -> usize requires i < v.len { i }
fn first(m: &mut Buf<Slot>[_], i: usize, f: fn(&mut V) -> Unit) -> usize {
    if 0usize < m.len {
        let s = buf_mut<Slot>(m, 0usize);
        match &mut *s { Full(v) => if i < v.len { f(v); get(&*v, i) } else { 0usize }, Empty => 0usize }
    } else { 0usize }
}
fn main[al: Alloc, fr: Free]() -> usize {
    let b: Buf<Slot>[_] = buf_with_capacity<Slot>[al](1usize);
    buf_push<Slot>[al](&mut b, Full(V { len: 4usize }));
    let x = first(&mut b, 2usize, |v: &mut V| -> Unit { (*v).len = 0usize; });
    destroy[fr] b;
    x
}
