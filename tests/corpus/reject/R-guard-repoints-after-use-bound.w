// corpus.md §5.K.150 R-guard-repoints-after-use-bound ❌ R-Bound: R-guard-repoints-after-use-kernel in a function whose `Throw` bound is inferred: the guard reads `r`, which borrows the moved `b`, before re-pointing it, so `c.throw` may not abort and `main`'s `Catch` fails `go`'s bound
// `r`'s first mention in the guard is the read `peek(r)`, so `r` is no local the guard only assigns (`walk::assigned_first`, decision 836) and the abort point's check of what the guard uses fails on `b`, a failure blamed on `c.throw`'s abort that inference narrows away (R-Bound clause 9). Without the read counted, only `run_guard` judged `r`, reporting R-Escape inside `go` with nothing to narrow (mutation survivor, decision 3940). Without boxes the moved value's storage is the same cell, so no monitor fires.
//~ ERROR R-Bound @15
struct S: forget {}
handler Catch for Throw { raise throw(m: Str) { () } }
fn peek(x: &S) -> Unit { () }
fn go[c: Throw]() -> Unit {
    let b = S {};
    let s2 = S {};
    let r = &s2;
    { r = &b; let d = b; c.throw("x") } on_abort { peek(r); r = &s2; () };
    ()
}
fn main() -> Unit {
    with c = Catch { go[c]() };
    ()
}
