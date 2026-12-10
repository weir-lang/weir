// corpus.md §5.R.1 A-held-task-param-never-aborts ✅ R-Bound: a task handed to capability parameter `t` performs `p.go()` on another capability parameter, and `main` supplies a `p` whose clause is `tail`: `f`'s inferred bound `p.go: tail` holds (R-Held clause 8; decision 12940)
// R-held-task-aborts-through-param with a handler that never aborts, as the root's `Alloc` and `Panic` are for a task that allocates or panics: the task's edge through `p` is blamed on `p.go`'s kind, which inference narrows. Value 1.
//~ OUTCOME value 1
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
handler Quiet for Op {
    tail go() { () }
}
fn f[t: Tasks portable migrates cross, p: Op](out: &Atomic[Int]) -> Unit {
    t.spawn(|| -> Unit { p.go(); let o = fetch_add(out, 1, SeqCst); () })
}
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with p = Quiet {
        with t = Exec(slots[al]()) {
            f[t, p](&out);
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
