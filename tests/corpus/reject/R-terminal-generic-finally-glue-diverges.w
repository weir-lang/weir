// corpus.md §5.O.1 R-terminal-generic-finally-glue-diverges ❌ R-Conform: a `terminal` clause installs a generic handler whose `finally` destroys its `T`, instantiated with a type whose glue diverges
// Decision 2581: `Keep<D>`'s `finally` runs `D`'s glue at the `with`'s exit. The `with` charged the glue of what its handler destroys as a `diverge` atom of its row, which no termination check reads, not as its own divergence, as a call charges it (`call_eff`); a `tail` clause's destroy was seen only through the perform's row. Unchecked, the glue's recursion exhausts the depth limit.
//~ ERROR R-Conform @13
//~ UNCHECKED inconclusive depth
struct D: destruct {} drop { spin() }
fn spin() -> Unit { spin() }
effect N { tail op nop() -> Unit; }
handler Keep<T>(x: T) for N {
    tail nop() { () }
    finally { let o = self.x; destroy o }
}
effect K { terminal op die() -> !; }
handler Die[f: Fatal] for K { terminal die() { with p = Keep<D>(D {}) { () }; f.fatal("x") } }
fn main[f: Fatal]() -> Unit {
    with k = Die[f] { k.die() }
}
