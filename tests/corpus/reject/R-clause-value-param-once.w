// corpus.md §5.O.2 R-clause-value-param-once ❌ R-HandOut: a `once` clause's value, the `with`'s, borrows the clause's by-value parameter
// Decision 3480. The clause cancels the body and its value becomes the `with`'s, read after the clause has returned.
//~ ERROR R-HandOut @6
//~ UNCHECKED violation borrow-liveness
effect P { once op peek(x: Int) -> Unit; }
handler H for P { once peek(x: Int) cont k { cancel k; &x } }
fn main() -> Int { let y = 1; let r = with h = H { h.peek(3); &y }; *r }
