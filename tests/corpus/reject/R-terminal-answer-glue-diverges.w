// corpus.md §5.O.1 R-terminal-answer-glue-diverges ❌ R-Conform: a `terminal` clause calls a function whose `with` body has a type whose glue diverges, which a clause of the handler destroys at the answer type `R`
// Decision 2581: `Done`'s clause destroys the `with`'s value at `R` (quiet), so `D`'s glue, which recurses forever, runs inside `g` under `die`. Before decision 2581 the `with` charged nothing for it: `g`'s divergence, read off the divergence call graph, had no edge to `D`'s glue, since only a declared type parameter made a handler generic there. `R` is a handler type parameter each `with` instantiates (R-Clause clause 7), so `g` reaches the glue of what it names. Unchecked, the glue's recursion exhausts the depth limit before `die` reaches an outer terminal op. Inside Kernel W, whose coarser call graph already rejected it.
//~ ERROR R-Conform @11
//~ UNCHECKED inconclusive depth
struct D: destruct {} drop { spin() }
fn spin() -> Unit { spin() }
effect Q { linear op a() -> Unit; }
handler Done[f: Fatal, al: Alloc] for Q { linear a() cont k { let r = resume k(()); destroy r; f.fatal("done") } }
fn g[f: Fatal, al: Alloc]() -> D { with h = Done[f, al] { h.a(); D {} } }
effect K { terminal op die() -> !; }
handler Die[f: Fatal, al: Alloc] for K { terminal die() { let d = g[f, al](); f.fatal("x") } }
fn main[f: Fatal, al: Alloc]() -> Unit {
    with k = Die[f, al] { k.die() }
}
