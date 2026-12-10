// corpus.md §5.O.2 R-clause-value-param-borrow ❌ R-HandOut: a borrow of a borrow parameter itself, not of its referent
// Decision 3480. `x: &Int` points into the perform site's frame, which outlives the clause, but `&x` borrows the parameter `x`, which does not (A-clause-value-param-referent is the neighbour).
//~ ERROR R-HandOut @6
//~ UNCHECKED violation borrow-liveness
effect P { tail op peek(x: &Int) -> &&Int; }
handler H for P { tail peek(x: &Int) { &x } }
fn main() -> Int { let y = 4; with h = H { let r = h.peek(&y); **r } }
