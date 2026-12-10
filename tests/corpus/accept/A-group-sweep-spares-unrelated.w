// corpus.md §5.R.9 A-group-sweep-spares-unrelated ✅ R-Device clause 15's sweep (the review's trace): a scope's task `T` parks forever and an unrelated task `U` parks on a key the scope's body wakes after its join; the sweep cancels only `T`, whose group's join is parked, the body resumes and wakes `U`, which runs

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
    finally { t.join(&self.g); t.close(self.g) }
}
// --- case ---
// `U` adds 10 and the body 1 after the join; `T`, cancelled, never adds 100. Value 11 on every path: `U` is not cancelled though it was parked when the workers went idle.
//~ OUTCOME value 11
//~ EVERY value 11
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        let w2 = t.waker();
        t.spawn(|| -> Unit { t.park(w2); let o = fetch_add(&out, 10, SeqCst); () });
        with s = Scope[t](t.open()) {
            let w1 = t.waker();
            s.fork(|| -> Unit { t.park(w1); let o = fetch_add(&out, 100, SeqCst); () });
            ()
        };
        let o = fetch_add(&out, 1, SeqCst);
        t.wake(w2)
    };
    atomic_load(&out, SeqCst)
}
