// corpus.md §5.L.4 A-guard-write-use-other-kernel ✅ R-guard-write-then-use-kernel's neighbour
// The guard writes `s3`, not the `b` that the guarded expression made `r` borrow, and uses `r` in the guard and after the `Catch` (decision 703).
//~ OUTCOME value ()
struct S: forget {}
handler Catch for Throw { raise throw(m: Str) { () } }
fn peek(x: &S) -> Unit { () }
fn main() -> Unit {
    let b = S {};
    let s2 = S {};
    let s3 = S {};
    let r = &s2;
    with c = Catch { { r = &b; c.throw("x") } on_abort { s3 = S {}; peek(r) } };
    peek(r)
}
