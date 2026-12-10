// corpus.md §5.L.4 R-guard-inner-store-write-use-after-kernel ❌ R-Loan
// An inner guard stores a borrow of `b` into `r`; the outer guard writes `b`, which ends that loan on the abort path, and `r` is used after the `Catch` (decision 709; inside Kernel W).
//~ ERROR R-Loan @12
struct S: forget {}
handler Catch for Throw { raise throw(m: Str) { () } }
fn peek(x: &S) -> Unit { () }
fn main() -> Unit {
    let b = S {};
    let s2 = S {};
    let r = &s2;
    with c = Catch { c.throw("x") on_abort { r = &b; } on_abort { b = S {}; } };
    peek(r)
}
