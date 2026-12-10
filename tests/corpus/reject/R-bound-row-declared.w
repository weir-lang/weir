// corpus.md §5.P R-bound-row-declared ❌ R-Bound

// `pub fn h[c: Rd row { Signal }]` supplied a handler whose `read` clause performs on `Signal` and `Stderr`: its clause row is not within the declared one. `h` declares `row { Signal }`; `Logged` also writes to `Stderr`.
//~ ERROR R-Bound @8
effect Rd { tail op read() -> Int; }
handler Logged[a: Signal, s: Stderr] for Rd { tail read() { a.store("r"); s.write("x"); 1 } }
pub fn h[c: Rd row { Signal }]() -> Int { c.read() }
fn main[a: Signal, s: Stderr]() -> Int { with c = Logged[a, s] { h[c]() } }
