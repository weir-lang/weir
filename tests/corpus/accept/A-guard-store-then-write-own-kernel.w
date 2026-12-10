// corpus.md §5.L.4 A-guard-store-then-write-own-kernel ✅ R-guard-store-write-after-kernel's neighbour
// The guard writes `b`, then borrows it into `r`: its own write precedes its loan, which the abort path therefore does not end, though the guard's loan ends are replayed there (decision 709; inside Kernel W).
//~ OUTCOME value ()
struct S: forget {}
handler Catch for Throw { raise throw(m: Str) { () } }
fn peek(x: &S) -> Unit { () }
fn main() -> Unit {
    let b = S {};
    let s2 = S {};
    let r = &s2;
    with c = Catch { c.throw("x") on_abort { b = S {}; r = &b; } };
    peek(r)
}
