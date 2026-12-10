// corpus.md §5.O.5 R-migrate-answer-glue-clause-holds ❌ R-Bound: as R-migrate-drop-glue, where a clause holds an `Rc` across `destroy r` of the `with`'s value at the opaque answer type `R`, whose body type has glue that installs `WorkStealing` and suspends
// Decision 2421. `Done`'s clause sees `destroy r` only through its answer bound, quiet when destroying `R` performs no effect, which `D`'s glue does not: so the destroy was no migration point, and `D`'s glue moves the task with `c` (migration monitor). Quiet now asks that the glue not move the task by itself either (R-Clause clause 9): R-Bound at the `with`.
//~ ERROR R-Bound @8
struct D: destruct {} drop { with io = WorkStealing { io.readable() } }
effect P { linear op a() -> Unit; }
handler Done[f: Fatal, al: Alloc] for P { linear a() cont k { let c = rc[al](1); let r = resume k(()); destroy r; let v = *c; destroy c; f.fatal("done") } }
fn main[f: Fatal, al: Alloc]() -> Int {
    let d = with h = Done[f, al] { h.a(); D {} };
    destroy d;
    0
}
