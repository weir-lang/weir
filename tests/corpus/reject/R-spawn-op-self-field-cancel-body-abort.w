// corpus.md §5.L.11 R-spawn-op-self-field-cancel-body-abort ❌ R-Loan, R-Spawn
// R-spawn-op-self-field-finally-body-write with `cancel k` for `resume k(())`: unwinding the body runs its `on_abort` guard, which writes `n.v` while the forked task still reads `*q` (decision 617). The guard's write ends `e`'s loan (R-Loan) and is R-Spawn beside the task, a live cross-thread child (R-Spawn clause 21, decision 13231). Data-race monitor.
//~ ERROR R-Loan @83
//~ ERROR R-Spawn @84
//~ UNCHECKED violation data-race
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
struct S: forget { v: Int }
effect E { once op wait() -> Unit; }
handler H[t: Tasks portable migrates cross](s: Slots[Unit, once], r: &Int) for E shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    finally {
        let q = self.r;
        with g = Scope[t](t.open()) {
            g.fork(|| -> Unit { let x = *q; if x == 5 { event("saw5") } else { event("saw0") } });
            if slot_next(self.s) {
                let k = slot_take(self.s);
                cancel k;
                slot_done(self.s)
            } else { () }
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let n = S { v: 0 };
    with t = Exec[th](slots[al]()) {
        t.yield_now();
        with e = H[t](slots[al](), &n.v) {
            e.wait() on_abort { n.v = 5 };
            ()
        }
    };
    n.v
}
