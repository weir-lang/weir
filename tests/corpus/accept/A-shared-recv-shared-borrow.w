// corpus.md §5.K.14 A-shared-recv-shared-borrow ✅ A shared borrow of a `shared` handler's state may be held while another of its clauses is entered; only an exclusive guard may not (R-Loan, Mode)

// (kills `src/check/edges.rs:226:33: replace match guard excl with true in Checker<'p>::state_loan`)
//~ OUTCOME value 1
//~ TRACE bump
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int) for Rd shared { tail peek() { &self.n } tail bump() { event("bump") } }
fn main() -> Int { with h = H(1) { let p = h.peek(); h.bump(); *p } }
//| handler H(n: Int): shared for Rd { tail peek() { &self.n } tail bump() { event("bump") } }
//| fn main() -> Int { with h = H(1) { let p = h.peek(); h.bump(); *p } }
