// corpus.md §5.L.4 A-clause-param-before-resume ✅ R-Escape

// The clause reads its borrow parameter before `resume`. The clause reads its borrow parameter before `resume`, while the body's frame is still there.
effect P { once op park(x: &Int) -> Int; }
handler H for P { once park(x: &Int) cont k { let y = *x; resume k(y) } }
fn main() -> Int { with p = H { let z = 5; p.park(&z) } }
