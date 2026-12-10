// corpus.md §5.P A-bound-terminates-row ✅ `pub fn h[c: Rd terminates]` supplied a handler with clause row `{Signal}`

// `terminates` admits every row without `diverge`. Value 1, trace `signal:r`.
//~ OUTCOME value 1
//~ TRACE signal:r
effect Rd { tail op read() -> Int; }
handler Logged[a: Signal] for Rd { tail read() { a.store("r"); 1 } }
pub fn h[c: Rd terminates]() -> Int { c.read() }
fn main[a: Signal]() -> Int { with c = Logged[a] { h[c]() } }
