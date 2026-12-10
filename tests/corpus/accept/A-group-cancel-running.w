// corpus.md §5.R.9 A-group-cancel-running ✅ R-Device clause 15: `slot_group_cancelled` read in the executor's `park` clause sees the group of the task whose continuation the clause captured; a task of a cancelled group parking is cancelled there, so the second task's wake readies nothing, one value on every path at two workers

// --- shared setup ---
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op cancel(g: &Group) -> Unit;
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail cancel(g: &Group) { slot_group_cancel(self.s, g) }
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { if slot_group_cancelled(self.s) { cancel k } else { slot_park(self.s, w, k) } }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            par[th] i in 0..2 {
                loop {
                    if slot_next(self.s) {
                        let k = slot_take(self.s);
                        resume k(());
                        slot_done(self.s)
                    } else {
                        break
                    }
                }
            };
            if slot_joined_parked(self.s) {
                let k = slot_take_joined_parked(self.s);
                cancel k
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
// `Scope`'s `finally` cancels its group before it joins; the first task parks after a yield and is cancelled at the park, so its write of 100 never happens; the second wakes the cancelled key and writes 1. Value 1 on every path.
//~ OUTCOME value 1
//~ EVERY value 1
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        with s = Scope[t](t.open()) {
            let w = t.waker();
            s.fork(|| -> Unit { t.yield_now(); t.park(w); let o = fetch_add(&out, 100, SeqCst); () });
            s.fork(|| -> Unit { t.yield_now(); t.yield_now(); t.wake(w); let o = fetch_add(&out, 1, SeqCst); () });
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
