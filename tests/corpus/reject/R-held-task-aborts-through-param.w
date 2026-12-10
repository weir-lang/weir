// corpus.md §5.R.1 R-held-task-aborts-through-param ❌ R-Bound: a task handed to capability parameter `t` performs `p.go()`, `fallible`, on another capability parameter, which `main` installs outside `t`'s `with`: `f`'s bound needs `p.go: tail`, which `H` does not give (R-Held clause 8; decision 12940)
// Decision 12940 (hole, found by hunt: stream GroupCore, round r12676). The task's abort leaves its base past `Exec`'s `finally` that resumed it, which ends with its table unconsumed; the check dropped the task's edges at its executor's level, which every capability parameter shares, so `p`'s went with `t`'s. Unchecked, the `linear` monitor fires at the `with`'s end.
//~ ERROR R-Bound @36
//~ UNCHECKED violation linear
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
fn f[t: Tasks portable migrates cross, p: Op](out: &Atomic[Int]) -> Unit {
    t.spawn(|| -> Unit { p.go(); let o = fetch_add(out, 1, SeqCst); () })
}
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with p = H {
        with t = Exec(slots[al]()) {
            f[t, p](&out);
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
