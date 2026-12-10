// corpus.md §5.L.5 R-noreentry-via-inst-callee ❌ R-NoReentry

// The same hand-off (as R-noreentry-via-inst) inside `go[c: Run, p: Poke]`; its summary records `p ↦ c`, and the call supplies `p = Poker[c]` (receiver-loan monitor). As R-noreentry-via-inst inside `go`, which cannot see `p`'s Δ_inst: its summary hands the obligation to the call, where `p = Poker[c]`.
//~ ERROR R-NoReentry @11
//~ UNCHECKED violation receiver-loan
effect Run { tail op run(f: fn() -> Unit) -> Unit; }
handler Runner(tag: Int) for Run { tail run(f: fn() -> Unit) { f() } }
effect Poke { tail op poke() -> Unit; }
handler Poker[r: Run](tag: Int) for Poke { tail poke() { r.run(|| -> Unit { event("inner") }) } }
fn go[c: Run, p: Poke]() -> Unit { c.run(|| -> Unit { p.poke() }) }
fn main() -> Unit { with c = Runner(0) { with p = Poker[c](0) { go[c, p]() } } }
