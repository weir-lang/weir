// corpus.md §5.R.1 A-held-task-callback-captures-outlive ✅ R-Held: `f` hands its executor parameter a task calling callback parameter `g`, whose literal captures `a`, bound outside the executor's `with`: `t: inside(g)`, inferred, holds (R-Held clause 10, R-Bound clause 21; decision 13070)
// The neighbour of R-held-task-callback-captures-end with `a` bound before the executor. Value 1.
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
fn f[t: Tasks portable migrates cross](g: fn() -> Unit portable) -> Unit {
    t.spawn(|| -> Unit { g() })
}
fn main[al: Alloc]() -> Int {
    let a = atomic(0);
    with t = Exec(slots[al]()) {
        f[t](|| -> Unit { let o = fetch_add(&a, 1, SeqCst); () });
        ()
    };
    atomic_load(&a, SeqCst)
}
