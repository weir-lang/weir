// corpus.md §5.W.6 A-disjoint-facts-ne-handed-none-to-self ✅ R-Disjoint: `i` equal to `j` and reassigned hands `j` no disequality with itself, so `j`'s `j != z` stays under the cap
// Forgetting `i` hands each `i − u ≠ c` on to `j`, the term it is equal to, except those with `u = j` itself: eight such would leave sixteen entries `j − j ≠ c` that crowd `j − z ≠ 0` past the cap (R-OverflowFact clauses 3, 7). Run, `noalias` sees two distinct elements.
//~ OUTCOME value 8
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_mut_checked as buf_mut};
fn both(x: &mut Int, y: &mut Int) -> Unit { *x = *x +% *y; *y = 2 }
fn pair[p: Panic](v: &mut Buf<Int>, j: usize, z: usize, i: usize) -> Unit {
    if j == z { return () } else { () };
    if i == add[p](j, 1usize) { return () } else { () };
    if i == add[p](j, 2usize) { return () } else { () };
    if i == add[p](j, 3usize) { return () } else { () };
    if i == add[p](j, 4usize) { return () } else { () };
    if i == add[p](j, 5usize) { return () } else { () };
    if i == add[p](j, 6usize) { return () } else { () };
    if i == add[p](j, 7usize) { return () } else { () };
    if i == add[p](j, 8usize) { return () } else { () };
    if i == j { () } else { return () };
    i = 0usize;
    let l = buf_mut<Int>[p](&mut *v, j);
    let r = buf_mut<Int>[p](&mut *v, z);
    both(l, r)
}
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](8usize);
    for k in 0usize..8usize { buf_push<Int>[a](&mut v, 3) };
    pair[p](&mut v, 0usize, 1usize, 0usize);
    let s = if 1usize < v.len { buf_get<Int>(&v, 0usize) +% buf_get<Int>(&v, 1usize) } else { 0 };
    destroy[f] v;
    s
}
