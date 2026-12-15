// corpus.md §5.K.14 A-loan-closure-call-no-cap ✅ A closure call enters only the capabilities the closure uses, so `p` may borrow `h`'s state across a call of a closure that uses none (R-Loan)

// (kills `src/check/edges.rs:247:36: replace match guard uids.contains(&c.uid) with true in Checker<'p>::loan_uses`) A closure call enters only the capabilities the closure uses: `f` uses none, so `p` may borrow `h`'s state across it (R-Loan).
//~ OUTCOME value 1
//~ TRACE f
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
fn main() -> Int { with h = H(1, 0) { let f = || -> Unit { event("f") }; let p = h.peek(); f(); *p } }
//| fn main() -> Int { with h = H(1, 0) { let f = || -> Unit { event("f") }; let p = h.peek(); f(); *p } }
