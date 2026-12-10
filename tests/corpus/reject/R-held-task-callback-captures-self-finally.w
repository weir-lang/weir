// corpus.md §5.R.1 R-held-task-callback-captures-self-finally ❌ R-Bound: `W`'s `finally` calls `f` with a literal reading `self.x`, and `f` hands `W`'s executor a task calling it: the task runs after `W`'s `with` ends (R-Held clause 10; decision 13070)
// Decision 13070, decision 9750's placement: the caller is a handler's `finally`. Unchecked, `object-liveness` fires.
//~ ERROR R-Bound @31
//~ UNCHECKED violation object-liveness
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
    tail op run() -> Unit;
}
fn f[t: Tasks portable migrates cross](g: fn() -> Unit portable) -> Unit {
    t.spawn(|| -> Unit { g() })
}
handler W[t: Tasks portable migrates cross](x: Atomic[Int]) for Run shared {
    tail run() { () }
    finally { f[t](|| -> Unit { let o = fetch_add(&self.x, 1, SeqCst); () }) }
}
fn main[al: Alloc]() -> Int {
    with t = Exec(slots[al]()) {
        with w = W[t](atomic(0)) {
            w.run();
            ()
        };
        ()
    };
    0
}
