// corpus.md §5.O.4 A-loan-state-via-glue-other ✅ R-Loan

// As R-loan-state-via-glue, with the `destroy` inside `with k = H(2, 0) { … }`: the glue resolves `Rd` to `k`. Value 1.
//~ OUTCOME value 1
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
struct D: destruct {} drop[e: Rd] { e.bump() }
fn main() -> Int { with h = H(1, 0) { let p = h.peek(); with k = H(2, 0) { let d = D {}; destroy d }; *p } }
