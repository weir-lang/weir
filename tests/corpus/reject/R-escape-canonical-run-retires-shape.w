// corpus.md §5.K.59 R-escape-canonical-run-retires-shape ❌ R-Loan: a canonical consumer pops the `Buf` its value borrows, so the callee's footprint changes its argument's shape
// `undo` pops `s.v` through `tx.m` where the guard runs, so `g` writes through `s` `{v}` and its shape, and the call ends the loan of `x`, an element borrow of `s.v` (R-Footprint clause 4, R-Loan; decision 720: the guard is the call `undo(tx)`). Unchecked, `x.n` reads a slot no longer initialised.
//~ ERROR R-Loan @27
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::pop as buf_pop, Buf::index_ref_checked as buf_ref_checked};
struct P: forget { n: Int }
struct S: destruct { v: Buf<Box[heap] P>, n: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
#[on_abort = undo]
struct Tx: linear { m: &mut Buf<Box[heap] P> }
fn undo[f: Free[heap]](tx: Tx) -> Unit {
    let o = buf_pop<Box[heap] P>(tx.m);
    match o { Some(b) => { destroy b; }, None => {} };
    discard tx
}
fn h[t: Throw](k: Int) -> Int { if k < 0 { t.throw("neg") } else { k } }
fn g[f: Free[heap], t: Throw](s: &mut S, k: Int) -> Unit {
    let tx = Tx { m: &mut s.v };
    let x = h[t](k) on_abort tx;
    discard tx
}
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let s = S { v: buf_with_capacity<Box[heap] P>[a](1usize), n: 2 };
    buf_push<Box[heap] P>[a](&mut s.v, new[a] P { n: 7 });
    let x = buf_ref_checked<Box[heap] P>[p](&s.v, 0usize);
    with c = Catch { g[f, c](&mut s, 0 -% 1) };
    let r = x.n;
    destroy s;
    r
}
