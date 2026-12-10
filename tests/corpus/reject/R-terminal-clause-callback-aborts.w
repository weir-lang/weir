// corpus.md §5.O.1 R-terminal-clause-callback-aborts ❌ R-Conform

// A `terminal` clause runs its op's callback arguments under its halting frame, so a `terminal` op's callback argument admits no edge: `g` aborts to `t`, the termination restriction's R-Conform at the perform (R-Perform clause 2, §8.7; R-Envelope before decision 3450). Terminal-return monitor.
//~ ERROR R-Conform @10
//~ UNCHECKED violation terminal-return
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
effect Die { terminal op die(f: fn() -> Unit) -> !; }
handler Fail[pr: Process] for Die { terminal die(f: fn() -> Unit) { f(); pr.abort() } }
fn main[pr: Process]() -> Unit {
    with t = Catch { with d = Fail[pr] { let g = || -> Unit { t.throw("cb") }; d.die(g) } }
}
//| handler Catch for Throw { raise throw(m: Str) { event("caught") } }
//| effect Die { terminal op die(f: fn() -> Unit) -> !; }
//| handler Fail[pr: Process] for Die { terminal die(f: fn() -> Unit) { f(); pr.abort() } }
//| fn main[pr: Process]() -> Unit {
//|     with t = Catch { with d = Fail[pr] { let g = || -> Unit { t.throw("cb") }; d.die(g) } }
//| }
