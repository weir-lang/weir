// corpus.md §5.R.9 R-group-moved-field-beside-finally ❌ R-Held, R-Forget: a forwarding handler's `finally` moves its group into a join that suspends, and the executor's clause keeps the group past `slot_group_close`'s position; a task forking into its own scope then reads the moved field

// --- shared setup ---
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    linear op join_close(g: Group) -> Unit;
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
    linear join_close(g: Group) cont k { slot_group_join(self.s, &g, k); forget g }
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
    finally { t.join_close(self.g) }
}
// --- case ---
// The twin of A-group-own-fork-during-join under sketch 2's `join(g: Group)` (the review's top finding): R-Held clause 11 admits a `Group` parameter only as `slot_group_close`'s operand. Unchecked, the forking task's `t.spawn_in(&self.g, f)` reads the field `finally` moved out (`object-liveness`).
//~ ERROR R-Forget @21
//~ ERROR R-Held @21
//~ UNCHECKED violation object-liveness
fn main[th: Threads, al: Alloc]() -> Int {
    let hits = atomic(0);
    with t = Exec[th](slots[al]()) {
        with s = Scope[t](t.open()) {
            s.fork(|| -> Unit {
                t.yield_now();
                s.fork(|| -> Unit { let o = fetch_add(&hits, 1, SeqCst); () });
                ()
            });
            ()
        };
        ()
    };
    atomic_load(&hits, SeqCst)
}
