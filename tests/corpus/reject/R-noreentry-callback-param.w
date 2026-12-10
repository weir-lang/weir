// corpus.md §5.M.3 R-noreentry-callback-param ❌ R-NoReentry

// `f` hands its callback `g` to an op of `r`; the caller's closure for `g` performs on `r`, so `r.run`'s clause would re-enter its own capability (receiver-loan monitor).
//~ ERROR R-NoReentry @9
//~ UNCHECKED violation receiver-loan
effect Run { tail op run(f: fn() -> Unit) -> Unit; }
handler H(tag: Int) for Run { tail run(f: fn() -> Unit) { f() } }
fn f[r: Run](g: fn() -> Unit) -> Unit { r.run(g) }
fn main() -> Unit { with r = H(0) { f[r](|| -> Unit { r.run(|| -> Unit { event("in") }) }) } }
