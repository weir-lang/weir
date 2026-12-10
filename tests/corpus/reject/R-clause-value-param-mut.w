// corpus.md §5.O.2 R-clause-value-param-mut ❌ R-HandOut: R-clause-value-param with an `&mut` of the parameter
// Decision 3480.
//~ ERROR R-HandOut @6
//~ UNCHECKED violation borrow-liveness
effect P { tail op peek(x: Int) -> &mut Int; }
handler H for P { tail peek(x: Int) { &mut x } }
fn main() -> Int { with h = H { let r = h.peek(3); *r } }
