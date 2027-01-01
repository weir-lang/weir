// corpus.md §5.W.6 R-disjoint-facts-pinned-same-const ❌ R-Loan: after `x = 1`, elements `x` and `1` are one
// `x` is equal to `1` (its bounds against `0` meet), so `x − 1 ≠ 0` is asked of the constant pair, whose difference is `0`; nor do `x`'s bounds keep it off `1` (R-Disjoint clause 3). Run unchecked, `both` is handed two `&mut` to element 1 and `noalias` fires.
//~ ERROR R-Loan @11
//~ UNCHECKED violation noalias
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_mut_checked as buf_mut};
fn both(x: &mut Int, y: &mut Int) -> Unit { *x = *x +% *y; *y = 2 }
fn pair[p: Panic](v: &mut Buf<Int>, x: usize) -> Unit {
    x = 1usize;
    let l = buf_mut<Int>[p](&mut *v, x);
    let r = buf_mut<Int>[p](&mut *v, 1usize);
    both(l, r)
}
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](8usize);
    for k in 0usize..8usize { buf_push<Int>[a](&mut v, 3) };
    pair[p](&mut v, 0usize);
    let s = if 1usize < v.len { buf_get<Int>(&v, 0usize) +% buf_get<Int>(&v, 1usize) } else { 0 };
    destroy[f] v;
    s
}
