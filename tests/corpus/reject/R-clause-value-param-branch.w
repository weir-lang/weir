// corpus.md §5.O.2 R-clause-value-param-branch ❌ R-HandOut: R-clause-value-param on one arm of an `if`, the other a borrow parameter
// Decision 3480. Reported at the clause body's value.
//~ ERROR R-HandOut @9
//~ UNCHECKED violation borrow-liveness
effect P { tail op peek(x: Int, y: &Int) -> &Int; }
handler H for P {
    tail peek(x: Int, y: &Int) {
        let z = x +% 1;
        if z > 1 { &x } else { y }
    }
}
fn main() -> Int { let w = 2; with h = H { let r = h.peek(3, &w); *r } }
