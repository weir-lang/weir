// corpus.md §5.O.2 R-clause-value-param-copy ❌ R-HandOut: R-clause-value-param with the borrow of the parameter copied through a clause local
// Decision 3480. The value is `b`, a copy of `a`, which borrows parameter `x`: the block's end passes `x` through, and the clause's end rejects it.
//~ ERROR R-HandOut @6
//~ UNCHECKED violation borrow-liveness
effect P { tail op peek(x: Int) -> &Int; }
handler H for P { tail peek(x: Int) { let a = &x; let b = a; b } }
fn main() -> Int { with h = H { let r = h.peek(3); *r } }
