// corpus.md §5.P.3 R-pub-held-dispatch-local ❌ R-Bound

// A-pub-raise-callback-supply's boundary for dispatch: `run`'s `held` parameter hands the handler a task, which a `cross` handler may start on another thread, so the callback's capability, which may dispatch so, still misses `pub fn go`'s `local` default; `go` declares `migrates`, so dispatch is the only component it misses (decision 5156).
//~ ERROR R-Bound @9
effect Ex { tail op run(f: held fn() -> Unit) -> Unit; }
handler Skip for Ex shared { tail run(f: fn() -> Unit) { () } }
pub fn go[e: Ex migrates]() -> Unit { e.run(|| -> Unit { event("ran") }) }
fn call(g: fn[e: Ex portable]() -> Unit) -> Unit { with h = Skip { g[h]() } }
fn main() -> Unit { call(fn[e: Ex portable] || -> Unit { go[e]() }) }
