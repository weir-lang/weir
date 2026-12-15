// corpus.md §5.O.7 A-loan-finally-self-across-inst ✅ R-loan-finally-own-inst-op-result's neighbour: `finally[c]` holds `&self.m`, a borrow of `V`'s own state, across `h.bump()`, which does not enter `V` (decision 294)

// Value 0.
//~ OUTCOME value 0
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
handler V[h: Rd](m: Int) for Rd {
    tail peek() { h.peek() }
    tail bump() { h.bump() }
    finally[c] { let p = &self.m; h.bump(); let v = *p; () }
}
fn main() -> Int { with h = H(1, 0) { with w = V[h](2) { 0 } } }
