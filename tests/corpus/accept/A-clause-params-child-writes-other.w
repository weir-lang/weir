// corpus.md §5.L.4 A-clause-params-child-writes-other ✅ R-Spawn: a clause's task writes through its parameter `a` while the clause reads its parameter `b`: distinct storage, since the perform site handed them (value 7)
// (bug, decision 497: both referents depend on the clause's `Frame` node, and the use of `b` met the child's writes there; the data-race monitor sees no race on any path) The task is forked on a `Scope` the clause installs; `H` is `shared`, holding no state, since an exclusive clause may not join a scope over an outer executor (R-Loan). The perform runs in a task of `main`'s executor, so the clause's read of `*b` runs beside the task on two workers.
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
//~ OUTCOME value 7
//~ EVERY value 7
effect E { once op f(a: &mut Int, b: &Int) -> Int; }
handler H[t: Tasks portable migrates cross] for E shared {
    once f(a: &mut Int, b: &Int) cont k {
        let v = with ns = Scope[t](t.open()) {
            ns.fork(|| -> Unit { *a = 5; });
            *b
        };
        resume k(v)
    }
}
struct R: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let x = 1;
    let y = 2;
    let r = R { v: 0 };
    with t = Exec[th](slots[al]()) {
        let rr = &mut r;
        let rx = &mut x;
        t.spawn(move(rr, rx) || -> Unit { (*rr).v = with h = H[t] { h.f(rx, &y) } });
        ()
    };
    r.v +% x
}
