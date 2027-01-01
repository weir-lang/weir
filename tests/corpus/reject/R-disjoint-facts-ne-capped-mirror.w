// corpus.md §5.W.6 R-disjoint-facts-ne-capped-mirror ❌ R-Loan: past the cap `x − y ≠ 17` goes from both terms, so after `x = y + 17` elements `y + 17` and `x` are one
// Seventeen disequalities `x − y ≠ c` pass the cap of sixteen: `x` drops its last, `x − y ≠ 17`, and `y` the mirror `y − x ≠ −17` with it (R-OverflowFact clause 3). A mirror left behind would outlive `x`'s reassignment and keep the two elements apart. Run unchecked, `both` is handed two `&mut` to element 17 and `noalias` fires.
//~ ERROR R-Loan @28
//~ UNCHECKED violation noalias
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index as buf_get, Buf::index_mut_checked as buf_mut};
fn both(x: &mut Int, y: &mut Int) -> Unit { *x = *x +% *y; *y = 2 }
fn pair[p: Panic](v: &mut Buf<Int>, x: usize, y: usize) -> Unit {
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
    if x == add[p](y, 16usize) { return () } else { () };
    if x == add[p](y, 17usize) { return () } else { () };
    x = add[p](y, 17usize);
    let l = buf_mut<Int>[p](&mut *v, add[p](y, 17usize));
    let r = buf_mut<Int>[p](&mut *v, x);
    both(l, r)
}
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](20usize);
    for k in 0usize..20usize { buf_push<Int>[a](&mut v, 3) };
    pair[p](&mut v, 0usize, 0usize);
    let s = if 1usize < v.len { buf_get<Int>(&v, 0usize) +% buf_get<Int>(&v, 1usize) } else { 0 };
    destroy[f] v;
    s
}
