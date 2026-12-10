// corpus.md §5.R.1 R-held-task-callback-aborts-between ❌ R-Bound, R-Held: the task calls callback `g`, which performs `p.go()`, `fallible`, on a handler `main` installs inside the executor's `with`: what `g` captures may end first, and a callback a task calls takes edges only to the task's executor (R-Held clauses 8, 10; decisions 13070, 13071)
// Decision 13070 (hole 12942's `cb-portable-between.w`). Unchecked, `go` is performed on an inactive handler: `ambient` fires.
//~ ERROR R-Bound @37
//~ ERROR R-Held @37
//~ UNCHECKED violation ambient
effect Tasks {
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec(s: Slots[Unit, once]) for Tasks shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
effect Op {
    fallible op go() -> Unit;
}
handler H for Op {
    fallible go() { abort(()) }
}
fn f[t: Tasks portable migrates cross](out: &Atomic[Int], g: fn() -> Unit portable) -> Unit {
    t.spawn(|| -> Unit { g(); let o = fetch_add(out, 1, SeqCst); () })
}
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec(slots[al]()) {
        with p = H {
            f[t](&out, || -> Unit { p.go() });
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
