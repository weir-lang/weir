// corpus.md §5.L.4 R-clause-param-after-cancel ❌ R-Escape

// `x` points into the body's frame, which `cancel k` unwound (borrow-liveness monitor).
//~ ERROR R-Escape @7
//~ UNCHECKED violation borrow-liveness
effect P { once op park(x: &Int) -> Unit; }
handler H for P { once park(x: &Int) cont k { cancel k; let y = *x; event("read"); () } }
fn main() -> Unit { with p = H { let z = 5; p.park(&z) } }
//| once park(x: &Int) cont k { cancel k; let y = *x; event("read"); () }
