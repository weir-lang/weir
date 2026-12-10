// corpus.md §5.V A-generic-drops-terminal ✅ R-Bound
// `destroy[p] x` with `T: drops {p}` narrows `p: Panic` from `raise` to `terminal`; supplying the root `Panic` (which is `terminal`) succeeds and halts inside the drop glue.
//~ OUTCOME halt "boom"
//~ TRACE fatal:boom
struct Bomb: destruct { m: Str } drop[p: Panic] { p.panic(self.m) }
fn kill<T: drops {p}>[p: Panic](x: T) -> Unit { destroy[p] x }
fn main[p: Panic]() -> Unit { kill<Bomb>[p](Bomb { m: "boom" }) }
