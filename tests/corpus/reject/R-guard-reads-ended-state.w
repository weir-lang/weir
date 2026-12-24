// corpus.md §5.G R-guard-reads-ended-state ❌ R-Bound: an `on_abort` guard outside a `with` reads a borrow of its state, which an abort crossing the `with` ended first
// R-held-owner-abort-past-with's cause with no owner (decision 15985): the abort left the crossed instance owned for the guards outside it.
//~ ERROR R-Bound @15
//~ UNCHECKED violation object-liveness
effect Ex { raise op boom() -> !; }
handler Catch for Ex { raise boom() { 7 } }
effect Peek { tail op peek() -> &Int; }
handler P(n: Int) for Peek { tail peek() { &self.n } }
fn eat[c: Ex]() -> Int {
    let z = 0;
    let x = &z;
    let i = { with b = P(9) { x = b.peek(); if coin() { c.boom() } else { () }; x = &z; 1 } } on_abort { let y = *x; () };
    *x
}
fn main() -> Int { with c = Catch { eat[c]() } }
