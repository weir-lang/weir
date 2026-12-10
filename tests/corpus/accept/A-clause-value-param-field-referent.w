// corpus.md §5.O.2 A-clause-value-param-field-referent ✅ R-clause-value-param-field's neighbour: the value is a borrow read out of a struct parameter's field, its referent's
// Decision 3480. `s.r` borrows `y`, the perform site's. Value 6.
//~ OUTCOME value 6
struct S: forget { a: Int, r: &Int }
effect P { tail op peek(s: S) -> &Int; }
handler H for P { tail peek(s: S) { s.r } }
fn main() -> Int { let y = 6; with h = H { let r = h.peek(S { a: 1, r: &y }); *r } }
