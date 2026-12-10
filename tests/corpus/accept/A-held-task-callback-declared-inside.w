// corpus.md §5.R.1 A-held-task-callback-declared-inside ✅ R-Bound: `pub fn f` declares `t: … inside(g)` and `g`'s envelope `{A}` (a `spawn` argument's, S cut), and `main` supplies an executor installed inside what the callback captures (R-Bound's lifetime row, R-Envelope clause 4; decisions 13070, 13071)
// The declared form of A-held-task-callback-captures-outlive. Value 1.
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
pub fn f[t: Tasks { spawn: tail } portable migrates cross inside(g)](g: fn() -> Unit within edges {A} portable) -> Unit {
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
