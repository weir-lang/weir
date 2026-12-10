// corpus.md §5.K.12 A-op-arg-abort-guarded ✅ R-Perform
// R-op-arg-abort with `on_abort { destroy a }` at the perform site (trace `caught`). Vehicle: `Run.run`'s clause calls its argument inline, so the argument's abort, `Can`'s `cancel`, crosses the perform site, where the guard destroys `a` (was a `Nursery.spawn_local` child run inline; the `Spawn` stack is gone).
//~ OUTCOME value 0
//~ TRACE caught
//~ EVERY value 0
effect Y { once op y(v: Int) -> Int; }
handler Can for Y { once y(v: Int) cont k { event("caught"); cancel k; 0 } }
effect R { tail op run(f: fn() -> Unit) -> Unit; }
handler Run for R shared { tail run(f: fn() -> Unit) { f() } }
fn main[al: Alloc]() -> Int {
    with c = Can {
        let a = tracked_arena[al]();
        with n = Run { n.run(|| -> Unit { let v = c.y(1); () }) on_abort { destroy a } };
        destroy a;
        1
    }
}
