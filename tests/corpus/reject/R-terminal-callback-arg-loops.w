// corpus.md §5.O.1 R-terminal-callback-arg-loops ❌ R-Conform (a `terminal` op's closure argument loops: the clause runs it under its halting frame)

// The clause `cb(); f.fatal("x")` runs the callback argument before its outer terminal op, so a looping closure makes the `terminal` clause diverge; the perform site sees the closure's `diverge` (R-Perform, R-Conform's termination restriction). Before decision 264 the loop was charged to `main` only. Unchecked, the run exhausts its fuel.
//~ ERROR R-Conform @8
//~ UNCHECKED inconclusive fuel
effect Die { terminal op die(f: fn() -> Unit) -> !; }
handler D[f: Fatal] for Die { terminal die(cb: fn() -> Unit) { cb(); f.fatal("x") } }
fn main[f: Fatal]() -> Int { with d = D[f] { d.die(|| -> Unit { loop {} }) } }
