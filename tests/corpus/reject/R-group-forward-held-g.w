// corpus.md §5.R.9 R-group-forward-held-g ❌ R-Held, R-Envelope: a forwarding handler `Mid` hands its clause's `held(g)` parameter on to `t.spawn_in(&self.g, f)`, its own group, so the task leaves the group its perform site named and the forking scope's join does not wait for it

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
// Only a plain `held` parameter may be forwarded (R-Held clause 1); a `held(g)` one is only `task_in(g, f)`'s (clause 11). Unchecked, `Scope2`'s join finds its group empty and returns; the task reads `x` after its block ended (`cont-capture`).
//~ ERROR R-Envelope @67
//~ ERROR R-Held @67
//~ UNCHECKED violation cont-capture
effect Hand {
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
}
handler Mid[t: Tasks portable migrates cross](g: Group) for Hand shared cross {
    tail spawn_in(g: &Group, f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    finally { t.join(&self.g); t.close(self.g) }
}
handler Scope2[t: Tasks portable migrates cross, m: Hand portable migrates cross](g: Group) for Fork shared cross {
    tail fork(f: fn() -> Unit) { m.spawn_in(&self.g, f) }
    finally { t.join(&self.g); t.close(self.g) }
}
struct S: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        with m = Mid[t](t.open()) {
            {
                let x = S { v: 5 };
                with s = Scope2[t, m](t.open()) {
                    s.fork(|| -> Unit { let o = fetch_add(&out, x.v, SeqCst); () });
                    ()
                };
                ()
            };
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
