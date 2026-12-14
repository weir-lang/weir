// corpus.md §5.R.9 A-group-cancel-spares-other-group ✅ R-Device clause 15: `slot_group_cancel` readies the parked tasks of the group cancelled and no other: a task of the cancelled group sees the flag and writes 1, a task of the other group stays parked until the sweep cancels it, so 100 is never added

// --- shared setup ---
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
    tail op cancel_group(g: &Group) -> Unit;
    tail op cancelled() -> Bool;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    tail cancel_group(g: &Group) { slot_group_cancel(self.s, g) }
    tail cancelled() { slot_group_cancelled(self.s) }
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
    tail op stop() -> Unit;
}
handler Scope[t: Tasks portable migrates cross](g: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    tail stop() { t.cancel_group(&self.g) }
    finally { t.join(&self.g); t.close(self.g) }
}
// --- case ---
// The fourth reading's kill program for `slot_group_cancel`'s parked sweep. The second group's `stop` op cancels its own group from one of its tasks; the outcome is 1 on every path: where the cancel runs before the first task parks, the clause's park readies that task at once (decision 14671), and it sees the flag.
//~ OUTCOME value 1
//~ OUTCOMES value 1
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        let wa = t.waker();
        let wb = t.waker();
        with s2 = Scope[t](t.open()) {
            s2.fork(|| -> Unit { t.park(wb); let o = fetch_add(&out, 100, SeqCst); () });
            with s1 = Scope[t](t.open()) {
                s1.fork(|| -> Unit { t.park(wa); if t.cancelled() { let o = fetch_add(&out, 1, SeqCst); () } else { () } });
                s1.fork(|| -> Unit { t.yield_now(); t.yield_now(); s1.stop() });
                ()
            };
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
