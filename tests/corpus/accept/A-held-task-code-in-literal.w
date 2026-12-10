// corpus.md §5.R.1 A-held-task-code-in-literal ✅ R-Held: the rewrite of a task calling a callback whose captures end first: the task's literal holds the code and borrows `out`, which `t: inside(out)` names (R-Held clause 10; decision 13070)
// The form R-held-task-callback-captures-end's message names: write the code the task runs in its literal. Value 1.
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
fn f[t: Tasks portable migrates cross](out: &Atomic[Int]) -> Unit {
    t.spawn(|| -> Unit { let o = fetch_add(out, 1, SeqCst); () })
}
fn main[al: Alloc]() -> Int {
    let a = atomic(0);
    with t = Exec(slots[al]()) {
        f[t](&a);
        ()
    };
    atomic_load(&a, SeqCst)
}
