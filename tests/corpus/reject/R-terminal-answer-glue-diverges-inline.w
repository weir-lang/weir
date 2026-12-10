// corpus.md §5.O.1 R-terminal-answer-glue-diverges-inline ❌ R-Conform: as R-terminal-answer-glue-diverges, with the `with` written in the `terminal` clause itself
// Decision 2581: the clause's `destroy r` runs `D`'s glue at the `with` in `die`, where the body enters `Done` (`h.a()`); the `with` now takes the glue's divergence into its own effect, as a call takes a destroyed type argument's (R-TypeBound clause 9). Unchecked, the glue's recursion exhausts the depth limit. Inside Kernel W.
//~ ERROR R-Conform @10
//~ UNCHECKED inconclusive depth
struct D: destruct {} drop { spin() }
fn spin() -> Unit { spin() }
effect Q { linear op a() -> Unit; }
handler Done[f: Fatal, al: Alloc] for Q { linear a() cont k { let r = resume k(()); destroy r; f.fatal("done") } }
effect K { terminal op die() -> !; }
handler Die[f: Fatal, al: Alloc] for K { terminal die() { let d = with h = Done[f, al] { h.a(); D {} }; f.fatal("x") } }
fn main[f: Fatal, al: Alloc]() -> Unit {
    with k = Die[f, al] { k.die() }
}
