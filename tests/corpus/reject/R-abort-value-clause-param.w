// corpus.md §5.O.2 R-abort-value-clause-param ❌ R-HandOut: an `abort` value borrows the `fallible` clause's parameter
// Decision 3480's hunt: the `abort` value becomes the `with`'s (R-HandOut clause 2), read after the clause and its parameter `x` have ended.
//~ ERROR R-HandOut @6
//~ UNCHECKED violation borrow-liveness
effect P { fallible op peek(x: Int) -> Unit; }
handler H for P { fallible peek(x: Int) { abort(&x) } }
fn main() -> Int { let y = 1; let r = with h = H { h.peek(3); &y }; *r }
