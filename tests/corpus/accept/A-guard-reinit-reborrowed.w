// corpus.md §5.L.4 A-guard-reinit-reborrowed ✅ After a guard re-initialises a local, a borrow taken after the abort is of its new value
// As R-guard-reinit-outer-borrow-kernel with `r` borrowed again after the `Catch` (decision 306).
//~ OUTCOME value ()
struct S: forget {}
handler Catch for Throw { raise throw(m: Str) { () } }
fn peek(x: &S) -> Unit { () }
fn main() -> Unit {
    let b = S {};
    let r = &b;
    with c = Catch { c.throw("x") on_abort { let d = b; b = S {}; } };
    r = &b;
    peek(r)
}
