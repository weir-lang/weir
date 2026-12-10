// corpus.md §5.P A-bound-row-declared ✅ As R-bound-row-declared with a handler that performs on `Signal` only

// Value 1, trace `signal:r`.
//~ OUTCOME value 1
//~ TRACE signal:r
effect Rd { tail op read() -> Int; }
handler Logged[a: Signal] for Rd { tail read() { a.store("r"); 1 } }
pub fn h[c: Rd row { Signal }]() -> Int { c.read() }
fn main[a: Signal]() -> Int { with c = Logged[a] { h[c]() } }
