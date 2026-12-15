// corpus.md §5.K.155 R-loan-clause-callback-delta ❌ R-HandOut, R-Bound: a clause holds a borrow of its Δ_inst `p`'s state across a call of its callback op argument, which enters `p`
// Decision 2965 (hole). The clause's record `loan of p across calls of f` went to the `with`, which cannot name `f`, an op argument; now handler code meets it where the callback is called, R-Loan blamed on the receiver, `p: shared` required. Receiver-loan monitor.
//~ ERROR R-HandOut @7
//~ ERROR R-Bound @11
//~ UNCHECKED violation receiver-loan
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
effect Run { tail op run(f: fn() -> Int) -> Int; }
handler K[p: Peek] for Run { tail run(f: fn() -> Int) { let q = p.peek(); let z = f(); *q +% z } }
fn main() -> Int {
    with p = P(1) { with k = K[p] { k.run(|| -> Int { let w = p.peek(); *w }) } }
}
