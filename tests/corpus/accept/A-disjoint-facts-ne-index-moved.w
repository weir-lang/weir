// corpus.md §5.W.6 A-disjoint-facts-ne-index-moved ✅ R-Disjoint: `i` reassigned after element `i` is borrowed, the borrow still differs from element `j`
// Forgetting `i` hands `i − j ≠ 0` on to the term pinned equal to it, the first range's ghost bound, which no write changes (R-OverflowFact clause 7), so the second borrow is still kept apart.
//~ OUTCOME value 6
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_mut_checked as buf_mut};
fn pair[p: Panic](v: &mut Buf<Int>, i: usize, j: usize) -> Unit {
    if i == j { () } else {
        let x = buf_mut<Int>[p](&mut *v, i);
        i = j;
        let y = buf_mut<Int>[p](&mut *v, i);
        *y = 5;
        *x = 1
    }
}
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](2usize);
    buf_push<Int>[a](&mut v, 3);
    buf_push<Int>[a](&mut v, 4);
    pair[p](&mut v, 0usize, 1usize);
    let s = if 1usize < v.len { buf_get<Int>(&v, 0usize) +% buf_get<Int>(&v, 1usize) } else { 0 };
    destroy[f] v;
    s
}
