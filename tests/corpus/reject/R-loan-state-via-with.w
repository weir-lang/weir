// corpus.md §5.O.4 R-loan-state-via-with ❌ R-HandOut, R-Loan

// As R-loan-state-via-inst, where `with g = G[h] { g.x() }` runs `G`'s `finally { e.bump() }` while `p` is live: a `with`'s `finally` took no `state_loan` (§8.9). Receiver-loan monitor. The `with` is rejected for its `finally`, and `g.x()` for `G`'s Δ_inst; a clause that bumps is the R-loan-state-via-inst path.
//~ ERROR R-HandOut @9
//~ ERROR R-Loan @15
//~ ERROR R-Loan @16
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
effect X { tail op x() -> Unit; }
handler G[e: Rd] for X { tail x() { () } finally { e.bump() } }
fn main() -> Int {
    with h = H(1) {
        let p = h.peek();
        with g = G[h] {
            g.x()
        };
        *p
    }
}

