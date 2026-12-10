// corpus.md §5.P A-bound-two-supplies ✅ One check of `fn h[c: Rd]() -> Int { c.read() }` serves calls with two different handlers

// Value 3. One check of `h`'s body serves both calls: neither handler's kind matters to it.
//~ OUTCOME value 3
effect Rd { tail op read() -> Int; }
handler One for Rd { tail read() { 1 } }
handler Two for Rd { tail read() { 2 } }
fn h[c: Rd]() -> Int { c.read() }
fn main() -> Int { let a = with c = One { h[c]() }; let b = with c = Two { h[c]() }; a +% b }
