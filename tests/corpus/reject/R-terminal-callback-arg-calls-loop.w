// corpus.md §5.O.1 R-terminal-callback-arg-calls-loop ❌ R-Conform (a `terminal` op's closure argument calls a function that loops)

// As R-terminal-callback-arg-loops, with the loop in `spin`, which the closure calls: the call graph charges `diverge` to the closure, and the perform site rejects it.
//~ ERROR R-Conform @9
//~ UNCHECKED inconclusive fuel
effect Die { terminal op die(f: fn() -> Unit) -> !; }
handler D[f: Fatal] for Die { terminal die(cb: fn() -> Unit) { cb(); f.fatal("x") } }
fn spin() -> Unit { loop {} }
fn main[f: Fatal]() -> Int { with d = D[f] { d.die(|| -> Unit { spin() }) } }
