// corpus.md §5.R.1 R-held-task-waits-and-aborts-through-param ❌ R-Held, R-Bound: a task handed to capability parameter `t` suspends on `p.wait()`, `linear`, and then aborts through `p.go()`, `fallible`: the suspension is R-Held in the task and the abort, a `raise` at that level too, needs `p.go: tail` of `f`'s bound (R-Held clause 8; decision 12940)
// Decision 12940's mutation pass: only a cancellation is refused with the suspension it ends, so an abort through the same handler is still reported, here as R-Bound at `main`'s call, which `H` fails (`task_edges`, `!raise && suspended.contains(&l)`). The base accepts it, and the `linear` monitor fires there as unchecked here: the abort leaves `Exec`'s table unconsumed (`linear` monitor).
//~ ERROR R-Held @33
//~ ERROR R-Bound @39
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
    linear op wait() -> Unit;
    fallible op go() -> Unit;
}
handler H for Op {
    linear wait() cont k { resume k(()) }
    fallible go() { abort(()) }
}
fn f[t: Tasks portable migrates cross, p: Op](out: &Atomic[Int]) -> Unit {
    t.spawn(|| -> Unit { p.wait(); p.go(); let o = fetch_add(out, 1, SeqCst); () })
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
