// corpus.md §5.W.6 R-disjoint-facts-bound-not-pinned ❌ R-Loan: `i < 6` and `j != 5` do not keep elements `i` and `j` apart
// An upper bound alone does not make `i` equal to a constant: only bounds against `0` that meet do (R-Disjoint clause 3), so `j ≠ 5` says nothing of `i − j`. Run unchecked with `i = j = 3`, `both` is handed two `&mut` to element 3 and `noalias` fires.
//~ ERROR R-Loan @12
//~ UNCHECKED violation noalias
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_mut_checked as buf_mut};
fn both(x: &mut Int, y: &mut Int) -> Unit { *x = *x +% *y; *y = 2 }
fn pair[p: Panic](v: &mut Buf<Int>, i: usize, j: usize) -> Unit {
    if j == 5usize { return () } else { () };
    if i < 6usize {
        let x = buf_mut<Int>[p](&mut *v, i);
        let y = buf_mut<Int>[p](&mut *v, j);
        both(x, y)
    } else { () }
}
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](8usize);
    for k in 0usize..8usize { buf_push<Int>[a](&mut v, 3) };
    pair[p](&mut v, 3usize, 3usize);
    let s = if 1usize < v.len { buf_get<Int>(&v, 0usize) +% buf_get<Int>(&v, 1usize) } else { 0 };
    destroy[f] v;
    s
}
