// corpus.md §5.K.12 A-reentry-helper-other ✅ R-NoReentry

// `cb[e2](|| -> Unit { e.go(…) })`: the closure re-enters `e`, and `cb` hands it to `e2` (trace `ok`). `cb` hands its callback to an op of `e2`; the closure re-enters only `e`, a different capability.
//~ OUTCOME value ()
//~ TRACE ok
effect E { tail op go(f: fn() -> Unit) -> Unit; }
handler H for E { tail go(f: fn() -> Unit) { f() } }
fn cb[e: E](g: fn() -> Unit) -> Unit { e.go(g) }
fn main() -> Unit { with e = H { with e2 = H { cb[e2](|| -> Unit { e.go(|| -> Unit { event("ok") }) }) } } }
