// corpus.md §5.J R-held-forwarded-op-edges-limit ❌ R-Envelope: a `Scope` forwards its `held` parameter, declared with no limit, to its executor's `spawn_in`, whose parameter declares `within edges {}`; the task yields to the executor (decision 13745)
// A forwarded `held` parameter takes the declared edges of the op it is handed to, as a callback passed on does (R-Envelope clauses 4, 12), so the forwarder's clause admits less than its own op lets the perform site supply, R-Envelope there (clause 11): its op must declare the limit (A-held-forwarded-op-edges-limit). Unchecked, `effect-row` fires where the task performs `yield_now`.
//~ ERROR R-Envelope @57
//~ UNCHECKED violation effect-row
// --- shared setup ---
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit within edges {}) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit within edges {}) -> Unit;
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
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Exec[th](slots[al]()) { with s = Scope[t](t.open()) { s.fork(|| -> Unit { t.yield_now(); event("child") }) } };
    1
}
