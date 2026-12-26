// corpus.md §5.K.208 R-conform-a-terminal-clause-whose-destructor-never-ends ❌ R-Conform: `Done`'s clause is `linear` where `a` is `raise`; the `terminal` clause ends a value whose destructor calls itself
// Found by breaking the self-hosted check: with a mutant of `Follow::follow` (row.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Conform @8
//~ UNCHECKED outcome
struct D: destruct {} drop { spin() }
fn spin() -> Unit { spin() }
effect Q { raise op a() -> Unit; }
handler Done[f: Fatal, al: Alloc] for Q { linear a() cont k { let r = resume k(()); f.fatal("done") } }
fn g[f: Fatal, al: Alloc]() -> D { with h = Done[f, al] { D {} } }
effect K { terminal op die() -> !; }
handler Die[f: Fatal, al: Alloc] for K { terminal die() { let d = g[f, al](); f.fatal("x") } }
fn main[f: Fatal, al: Alloc]() -> Unit {
    with k = Die[f, al] {}
}
