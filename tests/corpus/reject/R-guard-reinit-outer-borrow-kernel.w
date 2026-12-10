// corpus.md §5.L.4 R-guard-reinit-outer-borrow-kernel ❌ R-Loan

// R-guard-reinit-outer-borrow inside the kernel fragment, where the earlier value is a plain struct the guard moves out and replaces (the `GuardFrame.renews` replay of `KW.check`, `just model-diff`): `r` borrows `b`'s earlier value on the abort path, a dead generation (decision 306). Without boxes the old value's storage is the same cell, so no monitor fires.
//~ ERROR R-Loan @12
struct S: forget {}
handler Catch for Throw { raise throw(m: Str) { () } }
fn peek(x: &S) -> Unit { () }
fn main() -> Unit {
    let b = S {};
    let r = &b;
    with c = Catch { c.throw("x") on_abort { let d = b; b = S {}; } };
    peek(r)
}
