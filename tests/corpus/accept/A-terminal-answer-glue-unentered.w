// corpus.md §5.O.1 A-terminal-answer-glue-unentered ✅ R-terminal-answer-glue-diverges-inline's neighbour: the body never enters `Done`, so no clause runs and nothing destroys its value at `R`
// Decision 2581: a `with` destroys its body's type at `R` only where its body enters the instance, the one place a clause, and so a `destroy r`, can run. `die` keeps `d` and halts. Inside Kernel W.
//~ OUTCOME halt "x"
struct D: destruct {} drop { spin() }
fn spin() -> Unit { spin() }
effect Q { linear op a() -> Unit; }
handler Done[f: Fatal, al: Alloc] for Q { linear a() cont k { let r = resume k(()); destroy r; f.fatal("done") } }
effect K { terminal op die() -> !; }
handler Die[f: Fatal, al: Alloc] for K { terminal die() { let d = with h = Done[f, al] { D {} }; f.fatal("x") } }
fn main[f: Fatal, al: Alloc]() -> Unit {
    with k = Die[f, al] { k.die() }
}
