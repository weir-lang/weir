// corpus.md §5.O.1 A-terminal-clause-callback-no-edges ✅ R-Envelope

// A `terminal` clause calls a callback argument that takes no edge: `d.die(|| -> Unit { event("cb") })` (halt "abort", trace cb).
//~ OUTCOME halt "abort"
//~ TRACE cb
effect Die { terminal op die(f: fn() -> Unit) -> !; }
handler Fail[pr: Process] for Die { terminal die(f: fn() -> Unit) { f(); pr.abort() } }
fn main[pr: Process]() -> Unit {
    with d = Fail[pr] { let g = || -> Unit { event("cb") }; d.die(g) }
}
