// corpus.md §5.K.17 R-bound-row-through-callee ❌ R-Bound

// `g` forwards `c` to `h[c: Rd row { Signal }]`: it infers `row {Signal}` (not `terminates`), which `Logged` does not satisfy. (decision 126 mutation pass; kills `row_need`'s `&&` → `||`)
//~ ERROR R-Bound @9
effect Rd { tail op read() -> Int; }
handler Logged[a: Signal, s: Stderr] for Rd { tail read() { a.store("r"); s.write("x"); 1 } }
pub fn h[c: Rd row { Signal }]() -> Int { c.read() }
fn g[c: Rd]() -> Int { h[c]() }
fn main[a: Signal, s: Stderr]() -> Int { with c = Logged[a, s] { g[c]() } }
