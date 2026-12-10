// corpus.md §5.R.9 A-group-inline-exec-outer-stays ✅ R-Held clause 8: R-group-inline-exec-outer-migrates with the outer handler's clause not migrating: the task's perform on it moves nothing, so the scope's body may hold its `Rc` across the fork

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
handler Exec(s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { let k = task_in(g, f); resume k(()) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { let k = task(f); resume k(()) }
    finally {
        loop {
            {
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
// The accepted neighbour of hole 4. Value 6 on every path.
//~ OUTCOME value 6
//~ EVERY value 6
effect P { tail op go() -> Unit; }
fn hop() -> Unit { with w = WorkStealing { w.readable() } }
handler Wh for P { tail go() { () } }
// An executor that runs each task at once, inside the `spawn_in` perform, on the performer's stack;
// the task performs on an outer handler whose clause migrates; the scope's body holds an `Rc` across the fork.
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    let v = 0;
    with w = Wh {
        with t = Exec(slots[al]()) {
            with s = Scope[t](t.open()) { let r = rc[al](5); s.fork(|| -> Unit { w.go(); let o = fetch_add(&out, 1, SeqCst); () }); v = *r; destroy r; () };
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst) +% v
}
