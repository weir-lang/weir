// corpus.md §5.K.14 R-residual-capability-of-functions-that-call-each-other ❌ R-Residual: two functions that hand their `Alloc` to each other declare it and perform nothing on it, and a block is charged with it where it calls one
// The self-hosted checker charged the ops performed alone (decision 16612; the matrix rows frame-kernel-rec-view-{ex,sh}-ws-within).
//~ ERROR R-Residual @9
effect Yield { tail op yield_(v: Int) -> Unit; }
handler Sum for Yield { tail yield_(v: Int) { () } }
fn even[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); odd[y, a](i -% 1) } else { () } }
fn odd[y: Yield, a: Alloc](i: Int) -> Unit { if i > 0 { y.yield_(i); even[y, a](i -% 1) } else { () } }
fn main[al: Alloc]() -> Int {
    with s = Sum { within names only {Yield} { even[s, al](4) } };
    0
}
