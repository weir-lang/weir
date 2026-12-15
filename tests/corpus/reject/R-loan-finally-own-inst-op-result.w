// corpus.md §5.O.7 R-loan-finally-own-inst-op-result ❌ R-HandOut, R-Bound

// In `finally[c]`, `c.peek()` runs `V`'s `peek`, which returns a borrow of `h`'s state, and `h.bump()` enters `h` while it is live. The own capability's op results counted as borrows of `self` alone; they now follow its clauses' results, as at a perform site (decision 294). `V`'s body instance sees the loan and narrows its bound to `h: shared`, which `H` does not satisfy: R-Bound at the `with` (decision 334; with `H` `shared` the program is accepted and ends in an outcome). Receiver-loan monitor.
//~ ERROR R-HandOut @8
//~ ERROR R-Bound @14
//~ UNCHECKED violation receiver-loan
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(mut n: Int) for Rd { tail peek() { &self.n } tail bump() { self.n = self.n +% 1 } }
handler V[h: Rd] for Rd {
    tail peek() { h.peek() }
    tail bump() { h.bump() }
    finally[c] { let p = c.peek(); h.bump(); let v = *p; () }
}
fn main() -> Int { with h = H(1) { with w = V[h] { 0 } } }
