// corpus.md §5.R.1 R-held-task-callback-tail-between ❌ R-Bound: the task calls callback `g`, which performs `p.go()`, `tail`, on a handler `main` installs inside the executor's `with`: `g` captures `p`, which may end before the task runs (R-Held clause 10; decision 13070)
// Decision 13070 (hole 12942's `cb-portable-between-tail.w`): a `tail` op takes no edge, so only the capture refuses it. Unchecked, `ambient` fires.
//~ ERROR R-Bound @36
//~ UNCHECKED violation ambient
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
    tail op go() -> Unit;
}
handler H for Op {
    tail go() { () }
}
fn f[t: Tasks portable migrates cross](out: &Atomic[Int], g: fn() -> Unit portable) -> Unit {
    t.spawn(|| -> Unit { g(); let o = fetch_add(out, 1, SeqCst); () })
}
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec(slots[al]()) {
        with p = H {
            f[t](&out, || -> Unit { p.go() });
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
