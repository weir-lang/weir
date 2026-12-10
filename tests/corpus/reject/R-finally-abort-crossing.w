// corpus.md §5.P.2 R-finally-abort-crossing ❌ R-OnAbort

// As A-finally-abort-no-crossing, with the body `h.x(); t.throw("body")`: whether an abort crosses the `with` is decided at each `with`, so R-OnAbort at `finally`'s throw, with notes at the `with` and the body's throw. Unchecked, cleanup-escape monitor. As A-finally-abort-no-crossing, but the body throws across the `with`, so `finally` runs as cleanup and its raise escapes it (R-OnAbort at the `with`'s check).
//~ ERROR R-OnAbort @8
//~ UNCHECKED violation cleanup-escape
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect E { tail op x() -> Unit; }
handler H[t: Throw] for E { tail x() { event("x") } finally { t.throw("fin") } }
fn main() -> Unit { with t = Catch { with h = H[t] { h.x(); t.throw("body") } } }
