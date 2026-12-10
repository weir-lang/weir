// corpus.md §5.K.168 A-sched-point-generic-glue-drops-cap ✅ R-sched-point-generic-glue-loan's neighbour: the glue suspends only through the capability `T`'s `drops` bound hands it, which the generic body counts at `destroy t`
// Decision 2340: `DI`'s glue performs `w.wait()`, a `linear` op of the capability the destroy supplies; `f` destroys its `T` with `w`, so `destroy t` is a suspension the body sees, and R-TypeBound clause 11 admits `DI` (trace `wait`, value 1).
//~ OUTCOME value 1
//~ TRACE wait
effect Wt { linear op wait() -> Unit; }
handler Now for Wt { linear wait() cont k { event("wait"); resume k(()) } }
struct DI: destruct {} drop[w: Wt] { w.wait() }
fn f<T: drops {w}>[w: Wt](t: T) -> Int { destroy t; 1 }
fn main() -> Int { with w = Now { f<DI>[w](DI {}) } }
