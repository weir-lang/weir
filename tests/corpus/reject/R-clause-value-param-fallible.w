// corpus.md §5.O.2 R-clause-value-param-fallible ❌ R-HandOut: R-clause-value-param on a `fallible` clause that resumes with the borrow
// Decision 3480. A `fallible` clause's value is its op result, as a `tail` clause's.
//~ ERROR R-HandOut @6
//~ UNCHECKED violation borrow-liveness
effect P { fallible op peek(x: Int) -> &Int; }
handler H for P { fallible peek(x: Int) { &x } }
fn main() -> Int { with h = H { let r = h.peek(3); *r } }
