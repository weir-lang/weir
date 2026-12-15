// corpus.md §5.O.7 A-loan-inst-wrapper-own-state ✅ R-loan-inst-op-result's neighbour: `V`'s `peek` returns a borrow of its own state, so `p = w.peek()` is a loan of `w`'s state alone and `h.bump()` does not enter `w` (decision 294)

// `peek` declares `-> &{self} Int`: its result borrows its own handler's state, never a Δ_inst capability's (R-HandOut clause 6), so `w`'s node stands for `w` alone. Without the declaration `V`'s `peek` could hand out `h.peek()`'s result, and `p` would borrow `h`'s state too. Value 5.
//~ OUTCOME value 5
effect Rd { tail op peek() -> &{self} Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
handler V[h: Rd](m: Int) for Rd { tail peek() { &self.m } tail bump() { h.bump() } }
fn main() -> Int { with h = H(1, 0) { with w = V[h](5) { let p = w.peek(); h.bump(); *p } } }
