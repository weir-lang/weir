// corpus.md §5.K.14 A-live-next-unit-name ✅ Liveness ranges are exclusive at their end

// the same-named parameter of the function after `main` does not keep `main`'s `p` live across `bump` (R-Loan). (kills `src/check/live.rs:99:53: replace < with <= in Liveness::used`)
//~ OUTCOME value 1
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
fn main() -> Int { with h = H(1, 0) { let p = h.peek(); let v = *p; h.bump(); v } }
fn after(p: Int) -> Int { p }
//| fn main() -> Int { with h = H(1, 0) { let p = h.peek(); let v = *p; h.bump(); v } }
//| fn after(p: Int) -> Int { p }
