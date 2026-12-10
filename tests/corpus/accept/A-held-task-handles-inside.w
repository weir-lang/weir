// corpus.md §5.R.1 A-held-task-handles-inside ✅ R-Held: a task handed to capability parameter `t` installs `H` itself and performs its `fallible` op there: the abort ends the task's own `with` (R-Held clause 8; decision 12940)
// The rewrite R-held-task-aborts-through-param's diagnostic asks for: the error is handled inside the task, which goes on and counts. Value 1.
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
handler H for Op {
    fallible go() { abort(()) }
}
fn f[t: Tasks portable migrates cross](out: &Atomic[Int]) -> Unit {
    t.spawn(|| -> Unit { with q = H { q.go() }; let o = fetch_add(out, 1, SeqCst); () })
}
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec(slots[al]()) {
        f[t](&out);
        ()
    };
    atomic_load(&out, SeqCst)
}
