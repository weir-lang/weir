// corpus.md §5.L.4 R-guard-write-use-after-kernel ❌ R-Loan
// As R-guard-write-then-use-kernel, with `r` used after the `Catch` (decision 703).
//~ ERROR R-Loan @12
struct S: forget {}
handler Catch for Throw { raise throw(m: Str) { () } }
fn peek(x: &S) -> Unit { () }
fn main() -> Unit {
    let b = S {};
    let s2 = S {};
    let r = &s2;
    with c = Catch { { r = &b; c.throw("x") } on_abort { b = S {}; } };
    peek(r)
}
