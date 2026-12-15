// corpus.md §5.O.4 A-loan-with-field-borrow-entered-outside ✅ R-loan-with-field-borrow-entered's neighbour: `hh` is entered only before and after the `with` whose field borrows its state
// Decision 3047. The field's loan ends with the `with`, so `hh.bump()` and `g()` outside it meet no borrow.
//~ EVERY value 2
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
effect P { tail op p() -> Int; }
handler Hold(q: &Int) for P { tail p() { *self.q } finally { let z = *self.q; () } }
fn h[e: Rd](g: fn() -> Unit) -> Int { g(); let v = with c = Hold(e.peek()) { c.p() }; g(); v }
fn main() -> Int {
    with hh = H(1, 0) {
        hh.bump();
        let v = with c = Hold(hh.peek()) { c.p() };
        hh.bump();
        v +% h[hh](|| -> Unit { hh.bump() })
    }
}
