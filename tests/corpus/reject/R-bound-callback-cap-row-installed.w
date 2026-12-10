// corpus.md §5.J R-bound-callback-cap-row-installed ❌ R-BoundSupply: a helper supplies a callback whose envelope is `ground {diverge}` a `Log` handler it installs, which writes to `Stdout`
// The handler is installed in `run`, outside the closure, and handed to it for its capability parameter: its clause row holds `Stdout` and what `run`'s `s` may do, outside `names only {Log} ground {diverge}`, reported at the callback's call (R-BoundSupply). Unchecked, `effect-row` fires where `Loud`'s clause writes inside the callback's extent, which holds what each call hands it (decision 7110).
//~ ERROR R-BoundSupply @7
//~ UNCHECKED violation effect-row
effect Log { tail op log(x: Int) -> Unit; }
handler Loud[s: Stdout] for Log { tail log(x: Int) { s.write("log\n") } }
fn run[s: Stdout](f: fn[c: Log]() -> Int within names only {Log} ground {diverge}) -> Int { with q = Loud[s] { f[q]() } }
fn main[s: Stdout]() -> Int { run[s](fn[c: Log] || -> Int { c.log(1); 1 }) }
