// corpus.md §5.O.2 R-clause-value-param ❌ R-HandOut: a `tail` clause's value borrows its by-value parameter, which ends with the clause
// Decision 3480. `peek`'s clause returns `&x`; `x` is the clause's own parameter, gone once the clause returns, and `main` reads `*r` after (a hand-out, R-HandOut clause 2; decision 3660 moved it from R-Escape clause 12). Borrow-liveness monitor.
//~ ERROR R-HandOut @6
//~ UNCHECKED violation borrow-liveness
effect P { tail op peek(x: Int) -> &Int; }
handler H for P { tail peek(x: Int) { &x } }
fn main() -> Int { with h = H { let r = h.peek(3); *r } }
