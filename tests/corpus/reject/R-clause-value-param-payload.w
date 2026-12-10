// corpus.md §5.O.2 R-clause-value-param-payload ❌ R-HandOut: R-clause-value-param with the borrow in an `Option` payload
// Decision 3480.
//~ ERROR R-HandOut @6
//~ UNCHECKED violation borrow-liveness
effect P { tail op peek(x: Int) -> Option<&Int>; }
handler H for P { tail peek(x: Int) { Some<&Int>(&x) } }
fn main() -> Int { with h = H { match h.peek(3) { Some(r) => *r, None => 0 } } }
