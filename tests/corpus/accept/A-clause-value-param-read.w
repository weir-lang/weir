// corpus.md §5.O.2 A-clause-value-param-read ✅ R-clause-value-param's neighbour: the clause borrows its parameter only inside itself
// Decision 3480. The value is read through the borrow before the clause ends. Value 4.
//~ OUTCOME value 4
effect P { tail op peek(x: Int) -> Int; }
handler H for P { tail peek(x: Int) { let r = &x; *r +% 1 } }
fn main() -> Int { with h = H { h.peek(3) } }
