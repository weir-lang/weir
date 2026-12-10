// corpus.md §5.R.1 A-held-task-aborts-through-executor ✅ R-Held: a task handed to capability parameter `t` performs `t.stop()`, a `fallible` op of its executor, through a callee: its abort stops at the task's delimiter (R-Held clause 8; decision 12940)
// The neighbour of R-held-task-aborts-through-param on the executor's own op: `Exec`'s `stop` clause aborts, which ends the task and nothing else, so the counter stays 0 and `Exec`'s `finally` drains the table. Value 0.
//~ OUTCOME value 0
effect Tasks {
    tail op spawn(f: held fn() -> Unit) -> Unit;
    fallible op stop() -> Unit;
}
handler Exec(s: Slots[Unit, once]) for Tasks shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    fallible stop() { abort(()) }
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
fn g[c: Tasks portable migrates cross]() -> Unit { c.stop() }
fn f[t: Tasks portable migrates cross](out: &Atomic[Int]) -> Unit {
    t.spawn(|| -> Unit { g[t](); let o = fetch_add(out, 1, SeqCst); () })
}
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec(slots[al]()) {
        f[t](&out);
        ()
    };
    atomic_load(&out, SeqCst)
}
