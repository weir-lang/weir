// corpus.md §5.W.5 A-footprint-borrow-arg-keeps-element ✅ R-Footprint: an `&mut` local handed as it is to a callee that changes no shape behind it keeps an element borrow
// `bump` writes `s.n` only, so it changes no shape behind `s`; the argument is the parameter `s` itself, not `&mut …`, and its footprint is honoured as for a borrow expression (R-Footprint clause 4). Value 7.
//~ OUTCOME value 7
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref_checked as buf_ref_checked};
struct S: destruct { v: Buf<Int>[home], n: Int }
fn bump(s: &mut S[_]) -> Unit { s.n = s.n +% 1 }
fn f[p: Panic](s: &mut S[_]) -> Int {
    let e = buf_ref_checked<Int>[p](&s.v, 0usize);
    bump(s);
    *e
}
fn main[Alloc: Alloc, Free: Free, p: Panic]() -> Int {
    let s = S { v: buf_with_capacity<Int>[Alloc](1usize), n: 0 };
    buf_push<Int>[Alloc](&mut s.v, 7) on_abort { destroy s; };
    let r = f[p](&mut s) on_abort { destroy s; };
    destroy s;
    r
}
