// corpus.md §5.O.1 R-raise-op-closure-calls-callback-param ❌ R-Conform (a closure passed to a `raise` op calls a callback parameter, whose divergence is the caller's)

// Decision 3450. A clause of a `raise` op may be `terminal` (R-Conform clause 8), so the perform holds its arguments' code to the termination restriction (R-Perform clause 2): `h` cannot see whether `g` terminates, and the closure it passes calls `g`, so the perform is R-Conform as when `g` itself is passed on (R-terminal-callback-param-passed-on). `main` supplies a looping closure; unchecked, the run exhausts its fuel.
//~ ERROR R-Conform @8
//~ UNCHECKED inconclusive fuel
effect Die { raise op die(f: fn() -> Unit) -> !; }
handler Fail[pr: Process] for Die { terminal die(f: fn() -> Unit) { f(); pr.abort() } }
fn h[d: Die](g: fn() -> Unit) -> Unit { d.die(|| -> Unit { g() }) }
fn main[pr: Process]() -> Unit { with d = Fail[pr] { h[d](|| -> Unit { loop {} }) } }
