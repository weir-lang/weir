// corpus.md §5.L.5 A-noreentry-other-runner ✅ R-NoReentry

// `go[c, p]` with `p` built over another `Runner`. As R-noreentry-via-inst-callee with `p` built over another `Runner`.
//~ OUTCOME value ()
//~ TRACE inner
effect Run { tail op run(f: fn() -> Unit) -> Unit; }
handler Runner for Run { tail run(f: fn() -> Unit) { f() } }
effect Poke { tail op poke() -> Unit; }
handler Poker[r: Run] for Poke { tail poke() { r.run(|| -> Unit { event("inner") }) } }
fn go[c: Run, p: Poke]() -> Unit { c.run(|| -> Unit { p.poke() }) }
fn main() -> Unit { with c = Runner { with c2 = Runner { with p = Poker[c2] { go[c, p]() } } } }
