// corpus.md §5.S.2 A-loan-excl-reborrow-through-mut-mut ✅ R-Loan: `&mut **pp` passed to a call stores nothing into `*pp`, the borrow it is reached through
// `pp: &mut &mut Buf<Int>`: a store through the argument `&mut **pp` lands in the storage its place points to, `**pp`, whose `Buf<Int>` holds no borrow; `*pp`, which the argument's origins also name, is no storage the callee can reach (decision 644: a precision fix; excl-mut first rejected `f` with R-Loan, "may leave a borrow of what parameter `pp` points to stored in it"). Value 3.
//~ OUTCOME value 3
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_mut_checked as buf_mut_checked};
fn f[pn: Panic](pp: &mut &mut Buf<Int>) -> Int {
    let w = &mut **pp;
    let x = buf_mut_checked<Int>[pn](w, 0usize);
    *x = 3;
    *x
}
fn main[a: Alloc, fr: Free, pn: Panic]() -> Int {
    let v = buf_with_capacity<Int>[a](1usize);
    buf_push<Int>[a](&mut v, 1);
    let r = &mut v;
    let k = f[pn](&mut r);
    destroy[fr] v;
    k
}
