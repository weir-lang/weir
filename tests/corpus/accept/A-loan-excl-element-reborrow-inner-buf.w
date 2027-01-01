// corpus.md §5.S.2 A-loan-excl-element-reborrow-inner-buf ✅ R-Loan: an element of `Buf<&mut Buf<Int>>` reborrowed as `&mut **x` and passed to a call lends the inner buffer, not the outer one
// `x` borrows element 0 of `v`; `&mut **x` points where `v`'s storage holds borrows of (`**v`), so `buf_mut_checked` lends an element of the inner buffer and stores nothing into `*v`. `**v` is typed by the borrow it stands behind, `&mut Buf<Int>`, so no borrow lands in it either (decision 644: a precision fix; the base rejected `f` with R-ShapeStable and R-Escape, excl-mut first with R-Loan). Value 4.
//~ OUTCOME value 4
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut_checked as buf_mut_checked};
fn f[pn: Panic](v: &mut Buf<&mut Buf<Int>>) -> Int {
    let x = buf_mut_checked<&mut Buf<Int>>[pn](&mut *v, 0usize);
    let y = buf_mut_checked<Int>[pn](&mut **x, 0usize);
    *y = 4;
    *y
}
fn main[a: Alloc, fr: Free, pn: Panic]() -> Int {
    let b = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut b, 1);
    let v = buf_with_capacity<&mut Buf<Int>>[a](1usize);
    buf_push<&mut Buf<Int>>[a](&mut v, &mut b);
    let k = f[pn](&mut v);
    destroy[fr] v;
    destroy[fr] b;
    k
}
