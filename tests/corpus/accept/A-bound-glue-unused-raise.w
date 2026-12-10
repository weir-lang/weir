// corpus.md §5.K.17 A-bound-glue-unused-raise ✅ R-Bound

// As R-bound-glue-supply-raise with `struct Calm: destruct {} drop[p: Panic] { event("calm") }`, whose glue never panics: a destructor's bound starts at its declared kinds and narrows only the ops its body aborts through (R-DropRow clause 11), so `CatchPanic`'s `raise panic` satisfies it. Before decision 633, B₀ had no A edge on any op and this was R-Bound at the `destroy`.
//~ OUTCOME value ()
//~ TRACE calm
handler CatchPanic for Panic { raise panic(m: Str) { event("caught") } }
struct Calm: destruct {} drop[p: Panic] { event("calm") }
fn main() -> Unit { with cp = CatchPanic { let b = Calm {}; destroy[cp] b } }
