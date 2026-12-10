// corpus.md §5.O.1 A-raise-op-terminal-clause-callback ✅ a `raise` op's callback argument that takes no edge and terminates, under a `terminal` clause

// The neighbour of R-raise-op-terminal-clause-callback-aborts and -loops: the closure only records an event, so `Fail`'s `terminal` clause runs it and halts.
//~ OUTCOME halt "abort"
//~ TRACE cb
effect Die { raise op die(f: fn() -> Unit) -> !; }
handler Fail[pr: Process] for Die { terminal die(f: fn() -> Unit) { f(); pr.abort() } }
fn h[d: Die]() -> Unit { d.die(|| -> Unit { event("cb") }) }
fn main[pr: Process]() -> Unit { with d = Fail[pr] { h[d]() } }
