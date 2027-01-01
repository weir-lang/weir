// corpus.md §5.W.6 A-disjoint-facts-const-first-ne ✅ R-Disjoint: `j != 5` keeps element `j` apart from element `5` borrowed before it
// The disequality `j ≠ 5` against a constant keeps the two one-element ranges apart whichever is borrowed first (R-Disjoint clause 3). Run, `noalias` sees two distinct elements.
//~ OUTCOME value 6
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_mut_checked as buf_mut};
fn both(x: &mut Int, y: &mut Int) -> Unit { *x = *x +% *y; *y = 2 }
fn pair[p: Panic](v: &mut Buf<Int>, j: usize) -> Unit {
    if j == 5usize { return () } else { () };
    let x = buf_mut<Int>[p](&mut *v, 5usize);
    let y = buf_mut<Int>[p](&mut *v, j);
    both(x, y)
}
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](8usize);
    for k in 0usize..8usize { buf_push<Int>[a](&mut v, 3) };
    pair[p](&mut v, 3usize);
    let s = if 1usize < v.len { buf_get<Int>(&v, 0usize) +% buf_get<Int>(&v, 1usize) } else { 0 };
    destroy[f] v;
    s
}
