// corpus.md §5.R.9 A-group-cancel-park-nested-handlers ✅ R-Device clause 16: whether a `slot_park` of a task of a cancelled group readies it at once is decided by the innermost frame of the table's own handler, its clause (readied) or its `finally` (parked plainly), past another handler's clause or `finally` that runs the park (decision 14675)
// --- shared setup ---
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op cancel(g: &Group) -> Unit;
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
}
effect Hops {
    linear op hop() -> Unit;
}
handler Hop(s: Slots[Unit, linear]) for Hops {
    linear hop() cont c { slot_push_ready(self.s, c) }
    finally {
        loop {
            if slot_next(self.s) {
                let c = slot_take(self.s);
                resume c(());
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
effect Go {
    linear op go() -> Unit;
}
handler Pass[fa: Alloc] for Go {
    linear go() cont c { resume c(()); event("back") }
}
handler Exec[al: Alloc](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail cancel(g: &Group) { slot_group_cancel(self.s, g) }
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { with h = Hop(slots[al]()) { h.hop(); slot_park(self.s, w, k) } }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                let w = slot_new(self.s);
                with h = Pass[al] { h.go(); slot_park(self.s, w, k) };
                slot_done(self.s);
                if slot_wake(self.s, w) { event("woke") } else { event("ready") };
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    ()
                }
            } else if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
effect Fork {
    tail op fork(f: held fn() -> Unit) -> Unit;
}
handler Scope[t: Tasks portable migrates cross](g: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    finally { t.cancel(&self.g); t.join(&self.g); t.close(self.g) }
}
// --- case ---
// The scope's `finally` cancels its group before its one task first runs, then joins. Each continuation the executor's `finally` takes from the ready queue it parks under a fresh key inside `Pass`'s `go` clause, whose `resume` runs that park (`back`): a `finally`'s park, so plain, and the wake readies it (`woke`). The task's own `park`, on a key no one wakes, runs from `Hop`'s `finally`, which resumes the rest of the clause's `with`: a clause's park, so the task is readied at once and adds 1. Value 1, trace `back, woke` for the task's start, its return from `park` and the join's continuation. Pins that only the table's own handler's frames decide: counting `Pass`'s clause readies the `finally`'s parks (`ready`), counting `Hop`'s `finally` parks the task's own for good (value 0).
//~ OUTCOME value 1
//~ TRACE back, woke, back, woke, back, woke
//~ EVERY value 1
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[al](slots[al]()) {
        with s = Scope[t](t.open()) {
            let w = t.waker();
            s.fork(|| -> Unit { t.park(w); let o = fetch_add(&out, 1, SeqCst); () });
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
