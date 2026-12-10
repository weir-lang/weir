// corpus.md §5.O.2 R-abort-value-state-escape ❌ R-HandOut

// `abort(v)` is the `with`'s value (decision 97): it may borrow what the handler's fields borrow, which `check_clauses` carries to the `with`'s value, never the handler's state, the perform site's frame or a clause local (`handed_value`, at the `abort`). `abort(&self.n)` outlives the state (§8.2). Object-liveness monitor.
//~ ERROR R-HandOut @7
//~ UNCHECKED violation object-liveness
effect Rd { fallible op peek() -> &{} Int; }
handler H(n: Int) for Rd { fallible peek() { abort(&self.n) } }
fn main() -> Int {
    let y = 1;
    let q = with h = H(5) { h.peek() };
    *q
}
//| effect Rd { fallible op peek() -> &{} Int; }
//| handler H(n: Int) for Rd { fallible peek() { abort(&self.n) } }
//| fn main() -> Int {
//|     let y = 1;
//|     let q = with h = H(5) { h.peek() };
//|     *q
//| }
