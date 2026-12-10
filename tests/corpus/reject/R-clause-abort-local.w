// corpus.md §5.K.4 R-clause-abort-local ❌ R-Edge A clause's locals lie between its abort point and the outer handler (R-Edge, L_h); Core W reports R-Bound

// --- shared setup ---
struct Tok: linear {}
fn finish(t: Tok) -> Unit { discard t }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
// --- case ---
// Core W reports R-Bound (decision 125): the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds.
//~ ERROR R-Bound @14
//~ UNCHECKED violation linear
handler Catch for Throw { raise throw(m: Str) { 0 } }
effect Get { fallible op get() -> Int; }
handler Getter[t: Throw] for Get { fallible get() { let tok = Tok {}; let n = parse[t](0 -% 1); finish(tok); n } }
fn main() -> Int { with c = Catch { with g = Getter[c] { g.get() } } }
//| handler Catch for Throw { raise throw(m: Str) { 0 } }
//| effect Get { fallible op get() -> Int; }
//| handler Getter[t: Throw] for Get { fallible get() { let tok = Tok {}; let n = parse[t](0 - 1); finish(tok); n } }
//| fn main() -> Int { with c = Catch { with g = Getter[c] { g.get() } } }
