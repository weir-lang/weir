// corpus.md §5.R.4 A-shared-state-cell-finally-borrow ✅ value 1, trace `two`: a `shared` handler's `finally[c]` borrows its `mut` field `self.n`, enters `c.bump()`, which writes it, and reads the borrow after: a borrow made through handler state is no frozen referent
// R-SharedState clause 8 (design decision 87; decisions 8061, 8065) covers the clauses of a `shared` handler, not `finally`, which W-Type clause 15 also leaves out of shared-reached storage: no other task enters the instance there, and every route that hands a `finally` borrow beside a writer of the instance is refused by R-Loan's *Handing* (docs/research/shared-state-kernel.md §2, the `fin` rows). `p`, made through handler state (`Past::State`), freezes it only until the instance enters a clause (`M::through`, decision 7105), so `*p` reads the 2 `bump` wrote, as R-frozen-shared-state-written-through-field's op result did when it was accepted.
//~ OUTCOME value 1
//~ TRACE two
effect Rd { tail op peek() -> Int; tail op bump() -> Unit; }
handler F(mut n: Int) for Rd shared {
    tail peek() { self.n }
    tail bump() { self.n = self.n +% 1 }
    finally[c] { let p = &self.n; c.bump(); if *p == 2 { event("two") } else { event("other") } }
}
fn main() -> Int { with h = F(1) { h.peek() } }
