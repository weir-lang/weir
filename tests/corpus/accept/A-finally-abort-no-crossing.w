// corpus.md §5.P.2 A-finally-abort-no-crossing ✅ `handler H[t: Throw] for E { tail x() { … } finally { t.throw("fin") } }` installed inside `Catch`, with a body that takes no abort

// `finally` never runs as cleanup, so its A edge is allowed. Value `()`, trace `x, caught`.
//~ OUTCOME value ()
//~ TRACE x, caught
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect E { tail op x() -> Unit; }
handler H[t: Throw] for E { tail x() { event("x") } finally { t.throw("fin") } }
fn main() -> Unit { with t = Catch { with h = H[t] { h.x() } } }
