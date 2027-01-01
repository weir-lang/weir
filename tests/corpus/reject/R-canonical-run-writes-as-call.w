// corpus.md §5.K.59 R-canonical-run-writes-as-call ❌ R-Loan: a canonical consumer handed a value holding `&mut s.n` writes through it as the call `undo(tx)` does
// The canonical guard is the call `undo[…](tx)` checked where the abort runs it (decision 720), so `g`'s footprint through `s` is what that call gives it: a by-value argument holding an `&mut` writes all it reaches, as the same `g` calling `undo(tx)` directly does. The element borrow `x` of `s.v` holds a loan the call of `g` ends.
//~ ERROR R-Loan @21
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push, Buf::index_ref_checked as buf_ref_checked};
struct S: destruct { v: Buf<Int>, n: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
#[on_abort = undo]
struct Tx: linear { m: &mut Int }
fn undo(tx: Tx) -> Unit { *tx.m = 0; discard tx }
fn h[t: Throw](k: Int) -> Int { if k < 0 { t.throw("neg") } else { k } }
fn g[t: Throw](s: &mut S, k: Int) -> Unit {
    let tx = Tx { m: &mut s.n };
    let x = h[t](k) on_abort tx;
    discard tx
}
fn main[a: Alloc, f: Free, p: Panic]() -> Int {
    let s = S { v: buf_with_capacity<Int>[a](1usize), n: 2 };
    buf_push<Int>[a](&mut s.v, 10);
    let x = buf_ref_checked<Int>[p](&s.v, 0usize);
    with c = Catch { g[c](&mut s, 0 -% 1) };
    let r = *x +% s.n;
    destroy s;
    r
}
