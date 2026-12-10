// corpus.md §5.O.2 R-abort-value-field-borrow ❌ R-Escape

// As R-abort-value-state-escape with `abort(self.r)` for a field `r: &B` that borrows `b`, a block local: the `with`'s value borrows `b` past its block (§8.10). Borrow-liveness monitor.
//~ ERROR R-Escape @10
//~ UNCHECKED violation borrow-liveness
struct B: forget { v: Int }
effect Rd { fallible op peek() -> &B; }
handler H(r: &B) for Rd { fallible peek() { abort(self.r) } }
fn main() -> Int {
    let q = { let b = B { v: 3 }; with h = H(&b) { h.peek() } };
    q.v
}
