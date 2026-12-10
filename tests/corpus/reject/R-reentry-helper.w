// corpus.md §5.K.12 R-reentry-helper ❌ R-NoReentry

// `fn cb[e: E](g: fn() -> Unit) -> Unit { e.go(g) }` called as `cb[e](|| -> Unit { e.go(…) })`: `iface(cb)` records `g ↦ e` (receiver-loan monitor).
//~ ERROR R-NoReentry @9
//~ UNCHECKED violation receiver-loan
effect E { tail op go(f: fn() -> Unit) -> Unit; }
handler H(tag: Int) for E { tail go(f: fn() -> Unit) { f() } }
fn cb[e: E](g: fn() -> Unit) -> Unit { e.go(g) }
fn main() -> Unit { with e = H(0) { cb[e](|| -> Unit { e.go(|| -> Unit { () }) }) } }
