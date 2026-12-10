// corpus.md §5.O.1 A-terminal-generic-finally-glue-returns ✅ R-terminal-generic-finally-glue-diverges' neighbour: the glue `finally` runs at `T` returns
// Decision 2581: `Keep<D>`'s `finally` destroys a `D` whose glue records an event, so `die` reaches `f.fatal`.
//~ OUTCOME halt "x"
//~ TRACE drop, fatal:x
struct D: destruct {} drop { event("drop") }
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
