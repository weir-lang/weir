// corpus.md §5.O.2 A-clause-value-param-referent ✅ R-clause-value-param-borrow's neighbour: the value is the borrow parameter, which points into the perform site's frame
// Decision 3480. `y` outlives the `with`, so `*r` reads it. Value 4.
//~ OUTCOME value 4
effect P { tail op peek(x: &Int) -> &Int; }
handler H for P { tail peek(x: &Int) { x } }
fn main() -> Int { let y = 4; with h = H { let r = h.peek(&y); *r } }
