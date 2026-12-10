// corpus.md §5.O.5 R-migrate-canon-glue-bound-holds ❌ R-DropRow: R-migrate-generic-glue-callee-holds through a canonical declaration whose handler writes `T: drops {}`: an installation's `consume` destroys a `D` whose glue installs `WorkStealing` and suspends, while `f` holds an `Rc`
// Decision 2620. The declaration was checked with the declarations, where `D`'s glue summary was still its optimistic top, so it passed; the clause's destroy is no migration point to `f` (the empty pool migrates nothing), and `D`'s glue moves the task with `r` (migration monitor). The declaration is checked in `DropIt`'s unit now (R-TypeBound clause 11, R-Canon clause 8).
//~ ERROR R-DropRow @7
effect Consume<Self_> { tail op consume(x: Self_) -> Unit; }
handler DropIt<T: drops {}> for Consume<T> { tail consume(x: T) { destroy x } }
struct D: destruct {} drop { with io = WorkStealing { io.readable() } }
canon Consume<D> = DropIt<D>;
fn f<T: canon(Consume)>[alloc: Alloc](d: T) -> Int {
    let r = rc[alloc](1);
    with h = canon Consume<T> { h.consume(d) };
    let v = *r; destroy r; v
}
fn main[alloc: Alloc]() -> Int {
    f<D>[alloc](D {})
}
