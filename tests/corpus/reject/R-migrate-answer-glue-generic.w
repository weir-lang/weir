// corpus.md §5.O.5 R-migrate-answer-glue-generic ❌ R-TypeBound: as R-migrate-answer-glue-clause-holds, where the `with` is in a generic `g` whose body has type `T`: the clause destroys `g`'s `T`, which the caller instantiates with glue that installs `WorkStealing` and suspends
// Decision 2421. `T`'s drop row is empty, so `g`'s `with` met `Done`'s quiet answer bound, and `g` recorded no destruction of `T` (R-TypeBound clause 9): no call checked `T`'s glue, which moves the task with the clause's `c` (migration monitor). A `with` under a quiet answer bound now destroys the type parameters of its body type, so the call instantiating `T` with glue that may move the task by itself is R-TypeBound (clause 11).
//~ ERROR R-TypeBound @9
struct D: destruct {} drop { with io = WorkStealing { io.readable() } }
effect P { linear op a() -> Unit; }
handler Done[f: Fatal, al: Alloc] for P { linear a() cont k { let c = rc[al](1); let r = resume k(()); destroy r; let v = *c; destroy c; f.fatal("done") } }
fn g<T>[f: Fatal, al: Alloc](t: T) -> T { with h = Done[f, al] { h.a(); t } }
fn main[f: Fatal, al: Alloc]() -> Int {
    let d = g<D>[f, al](D {});
    destroy d;
    0
}
