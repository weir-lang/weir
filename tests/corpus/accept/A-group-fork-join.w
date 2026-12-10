// corpus.md §5.R.9 A-group-fork-join ✅ R-Held clauses 1 and 11 × R-Device clause 15: four tasks forked through `Scope`, a forwarding handler over a caller-supplied executor, each write a disjoint `&mut` moved into it; the `with` ends after `finally` joins them, so `main` reads every write, one value on every path at two workers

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
// `Scope.fork` forwards its `held` argument to `t.spawn_in(&self.g, f)` (R-Held clause 1's forwarding sentence): the task is the perform site's, held until `Scope`'s `with` ends, and counts in the group `self.g` until it ends (`task_in`). `Scope`'s `finally` joins (`slot_group_join` parks its continuation until the count is 0, then readies it with what the ends released) and closes. Value 10 on every path.
//~ OUTCOME value 10
//~ EVERY value 10
fn main[th: Threads, al: Alloc]() -> Int {
    let a = 0;
    let b = 0;
    let c = 0;
    let d = 0;
    with t = Exec[th](slots[al]()) {
        with s = Scope[t](t.open()) {
            let ra = &mut a;
            let rb = &mut b;
            let rc = &mut c;
            let rd = &mut d;
            s.fork(move(ra) || -> Unit { *ra = 1 });
            s.fork(move(rb) || -> Unit { *rb = 2 });
            s.fork(move(rc) || -> Unit { *rc = 3 });
            s.fork(move(rd) || -> Unit { *rd = 4 });
            ()
        };
        ()
    };
    a +% b +% c +% d
}
