// corpus.md §5.S.2 A-loan-param-mut-elem-write-local ✅ value 23: R-loan-param-mut-elem-write's neighbour, the element range lent from a local array
// The write through `e` lands on `a`, through no `&mut` that `r`'s storage holds: `v`'s loan of `r` lives on.
//~ OUTCOME value 23
use std::slice::{index_mut as elem_mut};
fn f(r: &mut Array[2] Int) -> Int {
    let a = [1, 2];
    let e = elem_mut<Int>(array_view_mut(&mut a), 0usize);
    let v = &r;
    *e = 22;
    array_get(&**v, 0usize) +% array_get(&a, 0usize)
}
fn main() -> Int { let n = [1, 2]; f(&mut n) }
