// corpus.md §5.O.2 R-clause-value-param-raise ❌ R-HandOut: R-clause-value-param-once with a `raise` clause
// Decision 3480. A `raise` clause runs at the `with` after the body has unwound; its parameter `x` ends with it.
//~ ERROR R-HandOut @6
//~ UNCHECKED violation borrow-liveness
effect P { raise op peek(x: Int) -> Unit; }
handler H for P { raise peek(x: Int) { &x } }
fn main() -> Int { let y = 1; let r = with h = H { h.peek(3); &y }; *r }
