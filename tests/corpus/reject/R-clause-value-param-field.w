// corpus.md §5.O.2 R-clause-value-param-field ❌ R-HandOut: R-clause-value-param through a field of a by-value struct parameter
// Decision 3480. `&s.b` borrows the parameter `s`'s own storage.
//~ ERROR R-HandOut @7
//~ UNCHECKED violation borrow-liveness
struct S: forget { a: Int, b: Int }
effect P { tail op peek(s: S) -> &Int; }
handler H for P { tail peek(s: S) { &s.b } }
fn main() -> Int { with h = H { let r = h.peek(S { a: 1, b: 2 }); *r } }
