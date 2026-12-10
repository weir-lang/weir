// corpus.md §5.O.1 R-raise-op-terminal-clause-callback-loops ❌ R-Conform (a `raise` op's callback argument loops, and a `terminal` clause may implement the op)

// As R-raise-op-terminal-clause-callback-aborts, with a looping closure: a clause of a `raise` op may be `terminal`, so the perform site admits no `diverge` either. Unchecked, the run exhausts its fuel.
//~ ERROR R-Conform @8
//~ UNCHECKED inconclusive fuel
effect Die { raise op die(f: fn() -> Unit) -> !; }
handler Fail[pr: Process] for Die { terminal die(f: fn() -> Unit) { f(); pr.abort() } }
fn h[d: Die]() -> Unit { d.die(|| -> Unit { loop {} }) }
fn main[pr: Process]() -> Unit { with d = Fail[pr] { h[d]() } }
