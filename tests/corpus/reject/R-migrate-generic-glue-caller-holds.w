// corpus.md §5.O.5 R-migrate-generic-glue-caller-holds ❌ R-TypeBound: as R-migrate-drop-glue-in-callee, where the callee destroys its `T` generically: its summary said it never migrates
// Decision 2340. `fn f<T>(d: T) -> Unit { destroy d }` is called as `f<D>(D {})` with `r` live; `f`'s summary did not migrate, since its body sees `D`'s glue only through `T`'s empty `drops` bound (migration monitor). Now R-TypeBound at the call (clause 11).
//~ ERROR R-TypeBound @8
struct D: destruct {} drop { with io = WorkStealing { io.readable() } }
fn f<T>(d: T) -> Unit { destroy d }
fn main[alloc: Alloc, fr: Free]() -> Int {
    let r = rc[alloc](1);
    f<D>(D {});
    let v = *r; destroy r; v
}
