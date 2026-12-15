// corpus.md §5.S A-loan-inst-read-before-resume ✅ R-loan-inst-across-resume's neighbour

// the clause reads `*p` before `resume`, so no borrow of `e`'s state is live when the body enters `e`. Value 1.
//~ OUTCOME value 1
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler E(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
effect P { once op park() -> Int; }
handler H[e: Rd] for P { once park() cont k { let p = e.peek(); let v = *p; resume k(v) } }
fn main() -> Int { with e = E(1, 0) { with h = H[e] { let x = h.park(); e.bump(); x } } }
