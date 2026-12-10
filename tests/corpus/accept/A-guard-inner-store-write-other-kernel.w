// corpus.md §5.L.4 A-guard-inner-store-write-other-kernel ✅ R-guard-inner-store-write-use-after-kernel's neighbour
// The inner guard stores a borrow of `b2`; the outer guard writes `b`, which ends no loan `r` holds (decision 709; inside Kernel W).
//~ OUTCOME value ()
struct S: forget {}
handler Catch for Throw { raise throw(m: Str) { () } }
fn peek(x: &S) -> Unit { () }
fn main() -> Unit {
    let b = S {};
    let b2 = S {};
    let s2 = S {};
    let r = &s2;
    with c = Catch { c.throw("x") on_abort { r = &b2; } on_abort { b = S {}; } };
    peek(r)
}
