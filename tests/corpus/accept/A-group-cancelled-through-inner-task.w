// corpus.md §5.R.9 A-group-cancelled-through-inner-task ✅ R-Device clause 15: a task of a cancelled group installs a one-thread executor whose task asks the outer executor `cancelled()`: the read skips the inner executor's task frame and answers for the outer task's group, `true`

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
            par[th] i in 0..1 {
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
handler Exec1(s: Slots[Unit, once]) for Tasks shared strict cross {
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
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
effect Pr {
    once op probe() -> Bool;
}
handler Prb[t: Tasks portable migrates cross] for Pr {
    once probe() cont k { resume k(t.cancelled()) }
}
// --- case ---
// The fourth reading's shape for `running_group`'s task-frame guard. One worker: the second task cancels the group while the first yields. Value 1.
//~ OUTCOME value 1
//~ EVERY value 1
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        with s1 = Scope[t](t.open()) {
            s1.fork(|| -> Unit {
                t.yield_now();
                with e = Exec1(slots[al]()) {
                    e.spawn(|| -> Unit {
                        if t.cancelled() { let o = fetch_add(&out, 1, SeqCst); () } else { let o = fetch_add(&out, 100, SeqCst); () }
                    })
                }
            });
            s1.fork(|| -> Unit { s1.stop() });
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
