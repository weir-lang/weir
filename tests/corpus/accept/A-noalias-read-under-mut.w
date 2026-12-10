// corpus.md §5.S.6 A-noalias-read-under-mut ✅ value 20: a place read directly under a live `&mut` of it, in a callee whose parameter is marked `noalias` and around the call, before and after a write through the `&mut` (decision 7970)
// R-Loan admits a direct read under a live `&mut` (a read is no borrow, design decision 81), which Rust refuses. Inside `g` every access goes through `a` or `m = &mut *a`, both based on `a`; `main`'s `n` is read and written by its own routes only while no activation marking `n`'s referent is live. `noalias` stays quiet: it asks only that the activation's other routes not meet its parameter's.
fn g(a: &mut Int) -> Int {
    let m = &mut *a;
    let x = *a;
    *m = 5;
    let y = *a;
    *m = 6;
    x +% y +% *a
}
fn main() -> Int {
    let n = 1;
    let m = &mut n;
    let x = n;
    *m = 2;
    let v = g(m);
    x +% v +% n
}
