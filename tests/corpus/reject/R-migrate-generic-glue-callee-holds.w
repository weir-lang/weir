// corpus.md §5.O.5 R-migrate-generic-glue-callee-holds ❌ R-TypeBound: as R-migrate-drop-glue, where a generic `f` holds an `Rc` across `destroy t` of its `T`, which the caller instantiates with glue that installs `WorkStealing` and suspends
// Decision 2340. `f` sees `destroy t` only through `T`'s `drops` bound, which supplies nothing that migrates, so the destroy was no migration point, and `f`'s summary did not migrate either: `D`'s glue moves the task with `r` (migration monitor). The call instantiating `T` with glue that may move the task by itself is now R-TypeBound (clause 11).
//~ ERROR R-TypeBound @11
struct D: destruct {} drop { with io = WorkStealing { io.readable() } }
fn f<T>[alloc: Alloc](d: T) -> Int {
    let r = rc[alloc](1);
    destroy d;
    let v = *r; destroy r; v
}
fn main[alloc: Alloc]() -> Int {
    f<D>[alloc](D {})
}
