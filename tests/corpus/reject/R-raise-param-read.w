// corpus.md §5.L.4 R-raise-param-read ❌ R-Escape

// A `raise` clause runs after the body unwound: its borrow parameter is dangling from the start (borrow-liveness monitor). A `raise` clause runs after the body unwound to the `with`: its borrow parameter is dangling from the start.
//~ ERROR R-Escape @7
//~ UNCHECKED violation borrow-liveness
effect T2 { raise op boom(x: &Int) -> !; }
handler C for T2 { raise boom(x: &Int) { *x } }
fn f[t: T2]() -> Int { let z = 5; t.boom(&z) }
fn main() -> Int { with t = C { f[t]() } }
//| raise boom(x: &Int) { *x }
