// corpus.md §5.L.4 R-guard-store-write-after-kernel ❌ R-Loan
// A guard stores a borrow of `b` into the outer `r`; after the `Catch`, `b` is written and `r` used: the loan the guard took holds on the abort path, so the write ends it, as outside a guard (decision 709; inside Kernel W).
//~ ERROR R-Loan @13
struct S: forget {}
handler Catch for Throw { raise throw(m: Str) { () } }
fn peek(x: &S) -> Unit { () }
fn main() -> Unit {
    let b = S {};
    let s2 = S {};
    let r = &s2;
    with c = Catch { c.throw("x") on_abort { r = &b; } };
    b = S {};
    peek(r)
}
