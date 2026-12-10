// corpus.md §5.A A-with-state-field-named-ans ✅ R-Clause
// A handler state field named `ans` beside a `with` answer of another type: the native frame names its fields by role, so the field and the answer are distinct slots (decision 382).
//~ OUTCOME value 42
//~ TRACE
effect Rd { fallible op peek() -> Int; }
handler H(ans: Bool) for Rd { fallible peek() { if self.ans { abort(42) } else { abort(7) } } }
fn main() -> Int {
    let q = with h = H(true) { h.peek() };
    q
}
