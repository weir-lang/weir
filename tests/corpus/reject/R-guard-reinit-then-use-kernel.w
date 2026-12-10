// corpus.md §5.L.4 R-guard-reinit-then-use-kernel ❌ R-Loan
// R-guard-reinit-then-use inside the kernel fragment (`unwind` of `KW.check`, `just model-diff`): `r` borrows `b`'s earlier value where the guard uses it. Without boxes the old value's storage is the same cell, so no monitor fires (decision 319). The guard's write to `b`, where the abort runs it, ends the loan `r` holds: R-Loan at its read (decision 718).
//~ ERROR R-Loan @11
struct S: forget {}
handler Catch for Throw { raise throw(m: Str) { () } }
fn peek(x: &S) -> Unit { () }
fn main() -> Unit {
    let b = S {};
    let s2 = S {};
    let r = &s2;
    with c = Catch { { r = &b; c.throw("x") } on_abort { let d = b; b = S {}; peek(r) } };
    ()
}
