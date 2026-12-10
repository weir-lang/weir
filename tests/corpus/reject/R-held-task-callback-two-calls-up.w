// corpus.md §5.R.1 R-held-task-callback-two-calls-up ❌ R-Bound: `f2` passes its callback parameter on to `f`, which hands its executor parameter a task calling it: `f2` inherits `t: inside(g)`, which `main` fails with a literal capturing a local of the executor's `with` (R-Held clauses 5, 10; decision 13070)
// Decision 13070: the callback's captures are a node of `f2`'s too, which its call of `f` holds. Unchecked, `cont-capture` fires.
//~ ERROR R-Bound @32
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
fn f2[t: Tasks portable migrates cross](g: fn() -> Unit portable) -> Unit {
    f[t](g)
}
fn main[al: Alloc]() -> Int {
    with t = Exec(slots[al]()) {
        let a = atomic(0);
        f2[t](|| -> Unit { let o = fetch_add(&a, 1, SeqCst); () });
        ()
    };
    0
}
