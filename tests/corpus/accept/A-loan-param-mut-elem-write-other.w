// corpus.md §5.S.2 A-loan-param-mut-elem-write-other ✅ value 1: R-loan-param-mut-elem-write's neighbour, the element range lent from another parameter's referent
// The write through `e` goes through `q`'s `&mut`, which `r`'s storage does not hold: `v`'s loan of `r` lives on.
//~ OUTCOME value 1
use std::slice::{index_mut as elem_mut};
fn f(r: &mut Array[2] Int, q: &mut Array[2] Int) -> Int {
    let e = elem_mut<Int>(array_view_mut(q), 0usize);
    let v = &r;
    *e = 22;
    array_get(&**v, 0usize)
}
fn main() -> Int { let n = [1, 2]; let m = [3, 4]; f(&mut n, &mut m) }
