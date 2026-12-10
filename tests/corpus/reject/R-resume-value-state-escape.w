// corpus.md §5.O.2 R-resume-value-state-escape ❌ R-Escape

// As R-resume-value-field-borrow with `resume k(&self.n)`: the result borrows the `State` node and outlives the `with` (§8.2). Object-liveness monitor. Variant R-resume-value-state-escape-linear. As R-resume-value-field-borrow with `resume k(&self.n)`: `q` borrows the state, which ends with the `with` (R-Escape).
//~ ERROR R-Escape @12
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
effect Rd { once op peek() -> &Int; }
handler H(n: Int) for Rd { once peek() cont k { resume k(&self.n) } }
fn main() -> Int {
    let y = 1;
    let q = &y;
    with h = H(5) { q = h.peek(); 0 };
    *q
}
//| effect Rd { once op peek() -> &Int; }
//| handler H(n: Int) for Rd { once peek() cont k { resume k(&self.n) } }
//| fn main() -> Int {
//|     let y = 1;
//|     let q = &y;
//|     with h = H(5) { q = h.peek(); 0 };
//|     *q
//| }
