// corpus.md §5.S.6 A-noalias-param-range-elem-callee ✅ value 22: an element of a subview `range_mut` makes of a marked `&mut` array's view is written by a callee, and the array is then read through the parameter (decision 9130)
// The chain `array_view_mut(r)`, `range_mut` (`ptr_slice_mut` of a pointer `slice_ptr` took from the view), `index_mut_checked` (`ptr_mut` of a pointer `slice_ptr` took from the subview): each pointer keeps the `noalias` tag of the view it was taken from and each borrow made from a pointer takes the pointer's (`Value::Ptr::via`), so the element `set` writes is based on `r`. Before decision 9130 the subview's tag was `UNKNOWN`, `x`'s parent the root, and `noalias` fired at the read. Natively `value 22` at -O0 and -O2.
//~ OUTCOME value 22
use std::slice::{index_mut_checked as elem_mut, range_mut as sub_mut};
fn set(x: &mut Int) -> Unit { *x = 22 }
fn f[p: Panic](r: &mut Array[3] Int) -> Int {
    let s = sub_mut<Int>(array_view_mut(r), 1usize, 3usize);
    set(elem_mut<Int>[p](s, 0usize));
    array_get(&*r, 1usize)
}
fn main[p: Panic]() -> Int { let n = [1, 2, 3]; f[p](&mut n) }
