// corpus.md §5.K.4 R-finally-abort-local ❌ R-Edge `finally`'s locals lie between its abort point and the outer handler (R-Edge, L_h); Core W reports R-Bound

// --- shared setup ---
struct Tok: linear {}
fn finish(t: Tok) -> Unit { discard t }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
// --- case ---
// Core W reports R-Bound (decision 125): the clauses are checked once, inference narrows the bound that would remove the error, and R-Bound is at the `with` whose capability or body does not satisfy the handler's bounds.
//~ ERROR R-Bound @14
//~ UNCHECKED violation linear
handler Catch for Throw { raise throw(m: Str) { () } }
effect Tick { tail op tick() -> Unit; }
handler Ticker[t: Throw] for Tick { tail tick() { () } finally { let tok = Tok {}; let n = parse[t](0 -% 1); finish(tok) } }
fn main() -> Unit { with c = Catch { with k = Ticker[c] { k.tick() } } }
//| handler Catch for Throw { raise throw(m: Str) { () } }
//| effect Tick { tail op tick() -> Unit; }
//| handler Ticker[t: Throw] for Tick { tail tick() { () } finally { let tok = Tok {}; let n = parse[t](0 - 1); finish(tok) } }
//| fn main() -> Unit { with c = Catch { with k = Ticker[c] { k.tick() } } }
