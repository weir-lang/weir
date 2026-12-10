// corpus.md §5.R.1 R-held-task-cancelled-through-param ❌ R-Held: a task handed to capability parameter `t` calls `g`, which suspends on capability parameter `p`, whose `once` clause cancels: the task suspends on another instance than its executor's (R-Held clause 8; decision 12940)
// Decision 12940's further route: a `once` op of another capability parameter, reached through a callee. The task's `S` edge on `p` is R-Held where it calls `g`; its A edge, `H`'s cancellation of that suspension, is refused with it. The cancellation would unwind the task past `Exec`'s `finally` that resumed it, which ends with its table unconsumed, as the hole's abort does; the check dropped the task's edges at its executor's level, which `p` shares. Unchecked, the `linear` monitor fires at the `with`'s end.
//~ ERROR R-Held @31
//~ UNCHECKED violation linear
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
    once op go() -> Unit;
}
handler H for Op {
    once go() cont k { cancel k }
}
fn g[c: Op]() -> Unit { c.go() }
fn f[t: Tasks portable migrates cross, p: Op](out: &Atomic[Int]) -> Unit {
    t.spawn(|| -> Unit { g[p](); let o = fetch_add(out, 1, SeqCst); () })
}
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with p = H {
        with t = Exec(slots[al]()) {
            f[t, p](&out);
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
