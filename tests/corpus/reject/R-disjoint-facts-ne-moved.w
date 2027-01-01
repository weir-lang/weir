// corpus.md §5.W.6 R-disjoint-facts-ne-moved ❌ R-Loan: `j = i` after `i != j` was learned, so elements `i` and `j` are one
// The assignment forgets `j` and its disequality with `i`, then assumes `j = i`: the two one-element ranges meet. Run unchecked, `both` is handed two `&mut` to one element and `noalias` fires.
//~ ERROR R-Loan @12
//~ UNCHECKED violation noalias
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_mut_checked as buf_mut};
fn both(x: &mut Int, y: &mut Int) -> Unit { *x = *x +% *y; *y = 2 }
fn pair[p: Panic](v: &mut Buf<Int>, i: usize, j: usize) -> Unit {
    if i == j { () } else {
        j = i;
        let x = buf_mut<Int>[p](&mut *v, i);
        let y = buf_mut<Int>[p](&mut *v, j);
        both(x, y)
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
