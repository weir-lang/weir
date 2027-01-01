// corpus.md §5.S.6 R-noalias-raw-slot ❌ R-Loan: an `&mut` of a `Buf` element, a raw slot, handed beside a closure writing it through a copy, by a callee (decision 7973)
// `buf_mut` borrows the element's raw slot (`Slot::Raw`). An access through a `ptr_mut` borrow counts for no route, but a marked parameter's tag reaches what it borrows: unchecked, `g` writes the slot through `a`, `f()` through `wr`'s `x`, and `g` reads it through `a`: `noalias`.
//~ ERROR R-Loan @13
//~ UNCHECKED violation noalias
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut_checked as buf_mut, Buf::slice_mut_checked as buf_slice_mut};
fn wr(x: &mut Int) -> Unit { *x = 2 }
fn g(a: &mut Int, f: fn() -> Unit) -> Int { *a = 1; f(); *a }
fn main[al: Alloc, p: Panic]() -> Int {
    let v = buf_with_capacity<Int>[al](1usize);
    buf_push<Int>[al](&mut v, 0);
    let a = buf_mut<Int>[p](&mut v, 0usize);
    let b = a;
    let r = g(a, || -> Unit { wr(b) });
    destroy[al] v;
    r
}
