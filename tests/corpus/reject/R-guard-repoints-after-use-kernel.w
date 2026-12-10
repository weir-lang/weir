// corpus.md §5.L.4 R-guard-repoints-after-use-kernel ❌ R-Escape: A-guard-repoints-before-use-kernel's neighbour: the guard reads `r`, which borrows the moved `b`, before re-pointing it
// Without boxes the moved value's storage is the same cell, so no monitor fires (decision 836).
//~ ERROR R-Escape @11
struct S: forget {}
handler Catch for Throw { raise throw(m: Str) { () } }
fn peek(x: &S) -> Unit { () }
fn main() -> Unit {
    let b = S {};
    let s2 = S {};
    let r = &s2;
    with c = Catch { { r = &b; let d = b; c.throw("x") } on_abort { peek(r); r = &s2; () } };
    ()
}
