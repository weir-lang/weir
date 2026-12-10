// corpus.md §5.R.9 A-group-nested-outer-capture ✅ R-Held clause 6 × nested scopes: a task forked on the outer scope from inside the inner one reads a local bound outside the outer `with`, and an inner task reads a local of the outer body, outside the inner `with`; each is held until its own scope's `with` ends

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
// `s1.fork`'s task is held until `s1`'s `with` ends, `s2.fork`'s until `s2`'s: each reads only what outlives that `with`. Value 7 on every path.
//~ OUTCOME value 7
//~ EVERY value 7
struct S: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        let x = S { v: 5 };
        with s1 = Scope[t](t.open()) {
            let y = S { v: 2 };
            with s2 = Scope[t](t.open()) {
                s1.fork(|| -> Unit { t.yield_now(); let o = fetch_add(&out, x.v, SeqCst); () });
                s2.fork(|| -> Unit { let o = fetch_add(&out, y.v, SeqCst); () });
                ()
            };
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
