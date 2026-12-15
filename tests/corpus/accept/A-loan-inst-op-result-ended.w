// corpus.md §5.O.7 A-loan-inst-op-result-ended ✅ As R-loan-inst-op-result with the borrow's last use before `w.bump()`

// Value 2.
//~ OUTCOME value 2
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
handler V[h: Rd] for Rd { tail peek() { h.peek() } tail bump() { h.bump() } }
fn main() -> Int { with h = H(1, 0) { with w = V[h] { let p = w.peek(); let v = *p; w.bump(); let q = w.peek(); v +% *q } } }
