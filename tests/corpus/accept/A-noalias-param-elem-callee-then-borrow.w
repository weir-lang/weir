// corpus.md §5.S.6 A-noalias-param-elem-callee-then-borrow ✅ value 22: an element of a marked `&mut` array's view, made by `std::slice::index_mut` from a pointer `slice_ptr` took from the view, is written by a callee, and the array is then read through a borrow of the parameter (decision 9130)
// R-loan-param-mut-elem-write-callee with `set(e)` and `let v = &r` swapped, so the write through `e` ends before `v` is taken; Rust accepts `let e = &mut r[0]; set(e); let v = &r; v[0]`. `get_mut` makes `e` by `ptr_mut(ptr_offset(slice_ptr(&*s), i))`, and the pointer keeps the `noalias` tag of the view it was taken from (`Value::Ptr::via`), so `e`, and `set`'s `x` made from it, are based on `r`. Before decision 9130 a pointer carried no tag, `x`'s parent was the root, and the write in `set` was another route than `r`: `noalias` fired at the read (mutant 57177 of the fixed mutation set). Natively `value 22` at -O0 and -O2, `r` marked `noalias` and every access to `*r` during `f` through a pointer based on it.
//~ OUTCOME value 22
use std::slice::{index_mut as elem_mut};
fn set(x: &mut Int) -> Unit { *x = 22 }
fn f(r: &mut Array[2] Int) -> Int {
    let e = elem_mut<Int>(array_view_mut(r), 0usize);
    set(e);
    let v = &r;
    array_get(&**v, 0usize)
}
fn main() -> Int { let n = [1, 2]; f(&mut n) }
