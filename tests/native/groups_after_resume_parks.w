// tests/native/groups.rs `group_cancelled_after_driving_own_continuation` (the second review of
// GroupNative, round r12676, `r4-after-resume-parks.w`): a `linear` clause resumes its own continuation, which parks
// again, then reads `slot_group_cancelled`: no task's group, trace `after-n`.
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
    linear op after() -> Unit;
    linear op before() -> Bool;
    once op drop_me() -> Unit;
    tail op kick(w: Waker) -> Unit;
}
handler Exec[th: Threads, fa: Alloc](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail cancel(g: &Group) { slot_group_cancel(self.s, g) }
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    linear after() cont k { resume k(()); if slot_group_cancelled(self.s) { event("after-c") } else { event("after-n") } }
    linear before() cont k { resume k(slot_group_cancelled(self.s)) }
    once drop_me() cont k { cancel k; if slot_group_cancelled(self.s) { event("drop-c") } else { event("drop-n") } }
    tail kick(w: Waker) { let b = slot_wake(self.s, w); () }
    finally {
        loop {
            par[th] i in 0..2 {
                loop {
                    if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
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
    tail op cancel() -> Unit;
}
handler Scope[t: Tasks portable migrates cross](g: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    tail cancel() { t.cancel(&self.g) }
    finally { t.join(&self.g); t.close(self.g) }
}


// A task cancels its scope, then performs `after`; the resumed task parks on a key a second task
// wakes later, so `after`'s resume returns with the task parked, not ended, and reads the flag.
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th, al](slots[al]()) {
        with s = Scope[t](t.open()) {
            let w = t.waker();
            s.fork(|| -> Unit { s.cancel(); t.after(); t.park(w); let o = fetch_add(&out, 1, SeqCst); () });
            s.fork(|| -> Unit { t.yield_now(); t.yield_now(); t.yield_now(); t.wake(w); let o = fetch_add(&out, 10, SeqCst); () });
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
