// corpus.md §5.O.2 A-abort-value-field-borrow ✅ R-Escape

// `abort(self.r)` with `r = &b`, and `b` outliving the `with` (value 3). An `abort` value that borrows only what the fields borrow may outlive the `with` while `b` lives (R-HandOut).
//~ OUTCOME value 3
struct B: forget { v: Int }
effect Rd { fallible op peek() -> &B; }
handler H(r: &B) for Rd { fallible peek() { abort(self.r) } }
fn main() -> Int {
    let b = B { v: 3 };
    let q = with h = H(&b) { h.peek() };
    q.v
}
