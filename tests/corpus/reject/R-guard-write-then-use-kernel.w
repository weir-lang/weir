// corpus.md §5.L.4 R-guard-write-then-use-kernel ❌ R-Loan
// R-guard-replace-then-use inside the kernel fragment (`unwind` of `KW.check`, `just model-diff`): the guard's write to `b` ends the loan `&b` that the guarded expression made `r` hold, and the guard reads `r` after it. Without boxes the write lands in the same cell, so no monitor fires (decision 703).
//~ ERROR R-Loan @11
struct S: forget {}
handler Catch for Throw { raise throw(m: Str) { () } }
fn peek(x: &S) -> Unit { () }
fn main() -> Unit {
    let b = S {};
    let s2 = S {};
    let r = &s2;
    with c = Catch { { r = &b; c.throw("x") } on_abort { b = S {}; peek(r) } };
    ()
}
