// corpus.md §5.W.6 A-disjoint-facts-ne-at-cap ✅ R-Disjoint: sixteen disequalities `x − y ≠ c`, the cap, are all kept, the last keeping elements `x` and `y + 15` apart
// A term keeps up to sixteen disequalities with other terms (R-OverflowFact clause 3); only a seventeenth drops one. Run, `noalias` sees two distinct elements.
//~ OUTCOME value 9
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_mut_checked as buf_mut};
fn both(x: &mut Int, y: &mut Int) -> Unit { *x = *x +% *y; *y = 2 }
fn pair[p: Panic](v: &mut Buf<Int>, x: usize, y: usize) -> Unit {
    if x == add[p](y, 0usize) { return () } else { () };
    if x == add[p](y, 1usize) { return () } else { () };
    if x == add[p](y, 2usize) { return () } else { () };
    if x == add[p](y, 3usize) { return () } else { () };
    if x == add[p](y, 4usize) { return () } else { () };
    if x == add[p](y, 5usize) { return () } else { () };
    if x == add[p](y, 6usize) { return () } else { () };
    if x == add[p](y, 7usize) { return () } else { () };
    if x == add[p](y, 8usize) { return () } else { () };
    if x == add[p](y, 9usize) { return () } else { () };
    if x == add[p](y, 10usize) { return () } else { () };
    if x == add[p](y, 11usize) { return () } else { () };
    if x == add[p](y, 12usize) { return () } else { () };
    if x == add[p](y, 13usize) { return () } else { () };
    if x == add[p](y, 14usize) { return () } else { () };
    if x == add[p](y, 15usize) { return () } else { () };
    let l = buf_mut<Int>[p](&mut *v, x);
    let r = buf_mut<Int>[p](&mut *v, add[p](y, 15usize));
    both(l, r)
}
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](20usize);
    for k in 0usize..20usize { buf_push<Int>[a](&mut v, 3) };
    pair[p](&mut v, 0usize, 1usize);
    let s = if 1usize < v.len { buf_get<Int>(&v, 0usize) +% buf_get<Int>(&v, 1usize) } else { 0 };
    destroy[f] v;
    s
}
