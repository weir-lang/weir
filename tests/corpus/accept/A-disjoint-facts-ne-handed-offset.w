// corpus.md §5.W.6 A-disjoint-facts-ne-handed-offset ✅ R-Disjoint: `i = x − 1` reassigned hands `i ≠ j` and `i ≠ j − 2` on to `x` as `x ≠ j + 1` and `x ≠ j − 1`
// Forgetting `i` hands each `i − j ≠ c` on to `x`, the term a kept bound makes it equal to (`i = x − 1`), as `x − j ≠ c + 1`, each checked against what `x` already keeps (R-OverflowFact clause 7), so elements `x` and `j + 1` stay apart. Run, `noalias` sees two distinct elements.
//~ OUTCOME value 9
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_mut_checked as buf_mut};
fn both(x: &mut Int, y: &mut Int) -> Unit { *x = *x +% *y; *y = 2 }
fn pair[p: Panic](v: &mut Buf<Int>, x: usize, j: usize) -> Unit {
    let i = sub[p](x, 1usize);
    if i == j { return () } else { () };
    if add[p](i, 2usize) == j { return () } else { () };
    i = j;
    let l = buf_mut<Int>[p](&mut *v, x);
    let r = buf_mut<Int>[p](&mut *v, add[p](j, 1usize));
    both(l, r)
}
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](8usize);
    for k in 0usize..8usize { buf_push<Int>[a](&mut v, 3) };
    pair[p](&mut v, 1usize, 1usize);
    let s = if 1usize < v.len { buf_get<Int>(&v, 0usize) +% buf_get<Int>(&v, 1usize) } else { 0 };
    destroy[f] v;
    s
}
