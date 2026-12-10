// corpus.md §5.P.2 R-bound-glue-supply-raise ❌ R-Bound

// As A-bound-glue-infers-terminal, with `destroy[cp] b` under `CatchPanic` (`raise panic`): R-Bound at the `destroy`, with a note at the glue's `p.panic`. Unchecked, the panic unwinds out of the glue (cleanup-escape monitor).
//~ ERROR R-Bound @8
//~ UNCHECKED violation cleanup-escape
handler CatchPanic for Panic { raise panic(m: Str) { event("caught") } }
struct Bomb: destruct {} drop[p: Panic] { p.panic("x") }
fn main() -> Unit { with cp = CatchPanic { let b = Bomb {}; destroy[cp] b } }
