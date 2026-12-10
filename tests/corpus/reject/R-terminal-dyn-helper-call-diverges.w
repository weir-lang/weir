// corpus.md §5.O.1 R-terminal-dyn-helper-call-diverges ❌ R-Conform: a `terminal` clause boxes a looping closure and runs it through a helper that calls the box
// Decision 2590: every call of a `dyn` box may diverge (R-Dyn clause 8), but that was charged only to the effect of the code making the call, while a caller reads its callee's divergence off the divergence call graph, which had no atom for it: `call` reached no `loop` and no cycle, so `die` saw no `diverge`. The graph now gives a unit calling a box `diverge` itself (R-NoAmbient clause 1), as a `loop` does. Unchecked, the box's `loop` exhausts the fuel before `die` reaches its outer terminal op.
//~ ERROR R-Conform @7
//~ UNCHECKED inconclusive fuel
fn call(g: &Box[_] dyn fn() -> Unit) -> Unit { g() }
effect K { terminal op die() -> !; }
handler Die[f: Fatal, al: Alloc, fr: Free] for K { terminal die() { let g = dyn[al] || -> Unit { loop {} }; call(&g); destroy[fr] g; f.fatal("x") } }
fn main[f: Fatal, al: Alloc, fr: Free]() -> Unit {
    with k = Die[f, al, fr] { k.die() }
}
