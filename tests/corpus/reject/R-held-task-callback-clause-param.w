// corpus.md §5.R.1 R-held-task-callback-clause-param ❌ R-Bound, R-Envelope: clause `run` of `W` passes its callback parameter `g` to `f`, which calls it in a task of `W`'s executor `t`: no caller sees the clause to check the closure, so the clause's `g` takes no edge there, and its captures are the perform site's (R-Held clauses 8, 10; decisions 13070, 13071)
// The perform site's literal captures `a`, a local of the executor's `with`, which ends before the task runs from `Exec`'s `finally`. Unchecked, `cont-capture` fires.
//~ ERROR R-Bound @31
//~ ERROR R-Envelope @31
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
effect Run {
    tail op run(g: fn() -> Unit portable) -> Unit;
}
fn f[t: Tasks portable migrates cross](g: fn() -> Unit portable) -> Unit {
    t.spawn(|| -> Unit { g() })
}
handler W[t: Tasks portable migrates cross] for Run {
    tail run(g: fn() -> Unit portable) { f[t](g) }
}
fn main[al: Alloc]() -> Int {
    with t = Exec(slots[al]()) {
        let a = atomic(0);
        with w = W[t] {
            w.run(|| -> Unit { let o = fetch_add(&a, 1, SeqCst); () });
            ()
        };
        ()
    };
    0
}
