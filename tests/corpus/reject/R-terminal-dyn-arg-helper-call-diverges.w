// corpus.md §5.O.1 R-terminal-dyn-arg-helper-call-diverges ❌ R-Conform: a `terminal` clause runs a box its op argument hands it, created outside the clause, through a helper
// Decision 2590: the box is written in `main`, outside any `terminal` clause, so charging a literal's body divergence where the literal is (as a closure's is charged to its creator) cannot see this run: only the call can, and `call`'s call of the box is `diverge` in the divergence call graph. Unchecked, the body's recursion exhausts the depth limit.
//~ ERROR R-Conform @8
//~ UNCHECKED inconclusive depth
fn spin() -> Unit { spin() }
fn call(g: &Box[_] dyn fn() -> Unit) -> Unit { g() }
effect K { terminal op die(g: &Box[_] dyn fn() -> Unit) -> !; }
handler Die[f: Fatal] for K { terminal die(g: &Box[_] dyn fn() -> Unit) { call(g); f.fatal("x") } }
fn main[f: Fatal, al: Alloc, fr: Free]() -> Unit {
    let g = dyn[al] || -> Unit { spin() };
    with k = Die[f] { k.die(&g) };
    destroy[fr] g
}
