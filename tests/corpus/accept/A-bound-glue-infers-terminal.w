// corpus.md §5.P.2 A-bound-glue-infers-terminal ✅ `struct Bomb: destruct {} drop[p: Panic] { p.panic("x") }` destroyed under the root `Panic`

// The glue is checked once; its A edge under the default `raise` kind would be R-DropRow, so inference narrows its bound to `panic: terminal`, which the root satisfies. Outcome halt `x`, trace `fatal:x`.
//~ OUTCOME halt "x"
//~ TRACE fatal:x
struct Bomb: destruct {} drop[p: Panic] { p.panic("x") }
fn main[p: Panic]() -> Unit { let b = Bomb {}; destroy b }
