// corpus.md §5.S.2 A-loan-param-mut-elem-borrow-after ✅ value 22: R-loan-param-mut-elem-write's neighbour, `v = &r` taken after the write through the element range
// The write ends no loan of `r` that is used after it.
//~ OUTCOME value 22
use std::slice::{index_mut as elem_mut};
fn f(r: &mut Array[2] Int) -> Int {
    let e = elem_mut<Int>(array_view_mut(r), 0usize);
    *e = 22;
    let v = &r;
    array_get(&**v, 0usize)
}
fn main() -> Int { let n = [1, 2]; f(&mut n) }
