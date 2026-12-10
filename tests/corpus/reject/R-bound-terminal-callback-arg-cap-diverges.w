// corpus.md §5.O.1 R-bound-terminal-callback-arg-cap-diverges ❌ R-Bound (a `terminal` op's closure argument performs on a capability whose clauses may loop)

// The closure's `r.read()` may diverge only if the `Rd` supplied for `r` does, so the perform's R-Conform is blamed on `r`'s row: inference bounds `r: Rd terminates`, which `Spin` (a looping clause) fails at the call in `main`. Unchecked, the run exhausts its fuel.
//~ ERROR R-Bound @11
//~ UNCHECKED inconclusive fuel
effect Die { terminal op die(f: fn() -> Unit) -> !; }
effect Rd { tail op read() -> Int; }
handler D[f: Fatal] for Die { terminal die(cb: fn() -> Unit) { cb(); f.fatal("x") } }
handler Spin for Rd { tail read() { loop {} } }
fn h[d: Die, r: Rd]() -> Unit { d.die(|| -> Unit { r.read(); () }) }
fn main[f: Fatal]() -> Unit { with d = D[f] { with r = Spin { h[d, r]() } } }
