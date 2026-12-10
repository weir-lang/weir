// corpus.md §5.K.17 R-bound-terminal-callback-arg-aborts ❌ R-Bound

// A `terminal` op's callback argument throws through `t`: inference narrows `t.throw` to `terminal`, which the root `Throw` does not satisfy (R-Bound at the call). Unchecked, terminal-return monitor. (decision 126 mutation pass; kills `check_perform`'s A-edge mask `delete !`)
//~ ERROR R-Bound @9
//~ UNCHECKED violation terminal-return
effect Die { terminal op die(f: fn() -> Unit) -> !; }
handler Fail[pr: Process] for Die { terminal die(f: fn() -> Unit) { f(); pr.abort() } }
fn h[t: Throw, d: Die]() -> Unit { d.die(|| -> Unit { t.throw("x") }) }
fn main[t: Throw, pr: Process]() -> Unit { with d = Fail[pr] { h[t, d]() } }
