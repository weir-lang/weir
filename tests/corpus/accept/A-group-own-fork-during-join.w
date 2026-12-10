// corpus.md §5.R.9 A-group-own-fork-during-join ✅ R-Held clause 1 × R-Device clause 15 (the review of sketch 2, change 1): a task captures the portable `Fork` token of its own `shared` scope and forks into it after a suspension, while `finally` may be parked in the join; the join borrows the group, so the field the forwarding clause reads is still there, and the join waits for the new task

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
// The first task yields, so with two workers `Scope`'s `finally` may already be parked in `t.join(&self.g)` when the task performs `s.fork`, whose clause reads `&self.g`. `task_in` counts the new task before the forking one ends, so the join is readied only once both ended. Value 2 on every path.
//~ OUTCOME value 2
//~ EVERY value 2
fn main[th: Threads, al: Alloc]() -> Int {
    let hits = atomic(0);
    with t = Exec[th](slots[al]()) {
        with s = Scope[t](t.open()) {
            s.fork(|| -> Unit {
                t.yield_now();
                s.fork(|| -> Unit { let o = fetch_add(&hits, 1, SeqCst); () });
                let o = fetch_add(&hits, 1, SeqCst);
                ()
            });
            ()
        };
        ()
    };
    atomic_load(&hits, SeqCst)
}
