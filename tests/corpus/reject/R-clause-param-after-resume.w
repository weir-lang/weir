// corpus.md §5.L.4 R-clause-param-after-resume ❌ R-Escape

// `resume k` returns after the body finished; `x` is read after (borrow-liveness monitor). `resume k` returns once the body has finished: `x` points into a frame that is gone.
//~ ERROR R-Escape @7
//~ UNCHECKED violation borrow-liveness
effect P { once op park(x: &Int) -> Unit; }
handler H[al: Alloc] for P { once park(x: &Int) cont k { resume k(()); let y = *x; event("read"); () } }
fn main[al: Alloc]() -> Unit { with p = H[al] { let z = 5; p.park(&z) } }
