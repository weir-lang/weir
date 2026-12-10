// corpus.md §5.O.1 A-terminal-answer-glue-returns ✅ R-terminal-answer-glue-diverges' neighbour: the glue the clause runs at `R` returns, so `die` reaches its outer terminal op
// Decision 2581: `D`'s glue only records an event; `Done`'s clause destroys the value and halts inside `g`, under `die`. Inside Kernel W.
//~ OUTCOME halt "done"
//~ TRACE drop, fatal:done
struct D: destruct {} drop { event("drop") }
effect Q { linear op a() -> Unit; }
handler Done[f: Fatal, al: Alloc] for Q { linear a() cont k { let r = resume k(()); destroy r; f.fatal("done") } }
fn g[f: Fatal, al: Alloc]() -> D { with h = Done[f, al] { h.a(); D {} } }
effect K { terminal op die() -> !; }
handler Die[f: Fatal, al: Alloc] for K { terminal die() { let d = g[f, al](); f.fatal("x") } }
fn main[f: Fatal, al: Alloc]() -> Unit {
    with k = Die[f, al] { k.die() }
}
