// corpus.md §5.K.17 A-finally-throws-after-clause-abort ✅ `handler H[t: Throw] for Try { fallible get() { abort(0) } finally { t.throw("fin") } }` inside `Catch`

// `abort(0)` ends at `H`'s own `with` and crosses nothing, so `finally` does not run as cleanup and may throw (no R-OnAbort). Value `()`, trace `caught`. `check₂` rejected it until decision 130 (its certificate's escapes were per handler, so the `abort(v)` was taken to escape through `finally`'s capability); with escapes per certificate pair and `finally` escapes checked per capability it accepts it. (kills `check_handler_body`'s `*t < my_level` → `<=`)
//~ OUTCOME value ()
//~ TRACE caught
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Try { fallible op get() -> Int; }
handler H[t: Throw] for Try { fallible get() { abort(0) } finally { t.throw("fin") } }
fn main() -> Unit { with c = Catch { let v = with h = H[c] { h.get() }; () } }
