// corpus.md §5.W.6 R-disjoint-facts-lt-not-pinned ❌ R-Loan: `i < k` and `j + 1 != k` do not keep elements `i` and `j` apart
// A kept bound `i − k ≤ −1` with no bound back does not make `i` equal to `k − 1`: only kept bounds both ways that meet do (R-Disjoint clause 3), so `j − k ≠ −1` says nothing of `i − j`. Run unchecked with `i = j = 3`, `k = 5`, `both` is handed two `&mut` to element 3 and `noalias` fires.
//~ ERROR R-Loan @12
//~ UNCHECKED violation noalias
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_mut_checked as buf_mut};
fn both(x: &mut Int, y: &mut Int) -> Unit { *x = *x +% *y; *y = 2 }
fn pair[p: Panic](v: &mut Buf<Int>, i: usize, j: usize, k: usize) -> Unit {
    if i >= k { return () } else { () };
    if add[p](j, 1usize) == k { return () } else { () };
    let x = buf_mut<Int>[p](&mut *v, i);
    let y = buf_mut<Int>[p](&mut *v, j);
    both(x, y)
}
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](8usize);
    for k in 0usize..8usize { buf_push<Int>[a](&mut v, 3) };
    pair[p](&mut v, 3usize, 3usize, 5usize);
    let s = if 1usize < v.len { buf_get<Int>(&v, 0usize) +% buf_get<Int>(&v, 1usize) } else { 0 };
    destroy[f] v;
    s
}
