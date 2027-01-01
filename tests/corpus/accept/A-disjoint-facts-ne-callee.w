// corpus.md §5.W.6 A-disjoint-facts-ne-callee ✅ R-Disjoint: `i != j` keeps elements `i` and `j` apart, both handed to one callee
// The `else` of `i == j` assumes the disequality `i − j ≠ 0` between two terms (R-OverflowFact clause 3); each range's bound is a ghost term equal to its index there, so the two one-element ranges differ (R-Disjoint clause 3). Run, `noalias` sees two distinct elements.
//~ OUTCOME value 11
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_mut_checked as buf_mut};
fn both(x: &mut Int, y: &mut Int) -> Unit { *x = *x +% *y; *y = 2 }
fn pair[p: Panic](v: &mut Buf<Int>, i: usize, j: usize) -> Unit {
    if i == j { () } else {
        let x = buf_mut<Int>[p](&mut *v, i);
        let y = buf_mut<Int>[p](&mut *v, j);
        both(x, y);
        *x = *x +% *y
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
