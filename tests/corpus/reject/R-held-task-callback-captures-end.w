// corpus.md §5.R.1 R-held-task-callback-captures-end ❌ R-Bound: `f` hands its executor parameter `t` a task that calls callback parameter `g`; `main` passes a literal capturing `a`, bound inside `t`'s `with`, so `t: inside(g)` fails (R-Held clauses 5, 10; decision 13070)
// Decision 13070 (hole 12942, found by review: ReviewHeld, round r12676). The task runs in `Exec`'s `finally`, after `a`'s scope ended; the check never asked that the executor end before what a callback parameter the task calls captures. Unchecked, `cont-capture` fires.
//~ ERROR R-Bound @29
//~ UNCHECKED violation cont-capture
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
    with t = Exec(slots[al]()) {
        let a = atomic(0);
        f[t](|| -> Unit { let o = fetch_add(&a, 1, SeqCst); () });
        ()
    };
    0
}
