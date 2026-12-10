// corpus.md §5.K.17 R-envelope-terminal-callback-suspends-narrows ❌ R-Conform

// The callback argument of a `terminal` op suspends (a `Fixed` S edge) and throws: the termination restriction's R-Conform stays in `h`, and the S cause keeps `t` unnarrowed. Before decision 3450 the edges were R-Envelope. Unchecked, `effect-row` fires at `p.park()`, the S edge leaving the `terminal` clause (decision 7114), before terminal-return would see the throw leave it. (decision 126 mutation pass; kills `check_perform`'s S-edge mask `delete !`)
//~ ERROR R-Conform @10
//~ UNCHECKED violation effect-row
effect Die { terminal op die(f: fn() -> Unit) -> !; }
effect Park { once op park() -> Unit; }
handler Fail[pr: Process] for Die shared { terminal die(f: fn() -> Unit) { f(); pr.abort() } }
handler Parker for Park { once park() cont k { resume k(()) } }
fn h[t: Throw, d: Die, p: Park]() -> Unit { d.die(|| -> Unit { p.park(); t.throw("x") }) }
fn main[t: Throw, pr: Process]() -> Unit { with d = Fail[pr] { with p = Parker { h[t, d, p]() } } }
