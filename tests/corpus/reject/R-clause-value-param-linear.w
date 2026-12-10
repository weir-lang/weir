// corpus.md §5.O.2 R-clause-value-param-linear ❌ R-HandOut: R-clause-value-param-once with a `linear` clause that resumes before its value
// Decision 3480. The body runs to its end inside `resume`; the clause's value, the `with`'s, still borrows its parameter.
//~ ERROR R-HandOut @6
//~ UNCHECKED violation borrow-liveness
effect P { linear op peek(x: Int) -> Unit; }
handler H[al: Alloc] for P { linear peek(x: Int) cont k { let u = resume k(()); &x } }
fn main[al: Alloc]() -> Int { let y = 1; let r = with h = H[al] { h.peek(3); &y }; *r }
