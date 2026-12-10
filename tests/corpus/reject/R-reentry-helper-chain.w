// corpus.md §5.K.12 R-reentry-helper-chain ❌ R-NoReentry

// `mid[e](g)` passes `g` to `cb[e]`, which hands a closure capturing it to `e.go`: the record composes through two summaries (receiver-loan monitor). `mid` passes `g` on to `cb`, which hands it, inside a closure, to an op of `e`: the obligation reaches `main` through two summaries.
//~ ERROR R-NoReentry @10
//~ UNCHECKED violation receiver-loan
effect E { tail op go(f: fn() -> Unit) -> Unit; }
handler H(tag: Int) for E { tail go(f: fn() -> Unit) { f() } }
fn cb[e: E](g: fn() -> Unit) -> Unit { let w = || -> Unit { g() }; e.go(w) }
fn mid[e: E](g: fn() -> Unit) -> Unit { cb[e](g) }
fn main() -> Unit { with e = H(0) { mid[e](|| -> Unit { e.go(|| -> Unit { () }) }) } }
