// corpus.md §5.K.45 A-shared-owner-mutex-field ✅ R-Spawn: R-shared-owner-field-writes' pool held in a `Mutex` field, whose payload only the lock's holder writes: the token stays portable, so two tasks may perform on it (value 1)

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
// Decision 3185 (kills `index.rs` `holds_in`'s guard `owner` → `false`, decision 2906): a field holding a region owner counts as written state, which makes the token non-portable, only outside a `Mutex` (R-Owner clause 12, R-SharedState clause 3); the mutant looked through the `Mutex` and rejected both forks. Ported from `NurseryOn` children (the `Spawn` stack is gone).
//~ OUTCOME value 1
//~ EVERY value 1
effect Mk { tail op mk() -> Int; }
handler PM(m: Mutex[Pool]) for Mk shared {
    tail mk() { 0 }
    finally { let m = self.m; destroy m }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with h = PM(mutex(pool[al]())) {
        with t = Exec[th](slots[al]()) {
            with s = Scope[t](t.open()) {
                s.fork(|| -> Unit { let v = h.mk(); () });
                s.fork(|| -> Unit { let v = h.mk(); () });
                ()
            };
            ()
        }
    };
    1
}
