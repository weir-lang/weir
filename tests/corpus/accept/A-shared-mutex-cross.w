// corpus.md §5.V A-shared-mutex-cross ✅ R-SharedState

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
// As A-shared-atomic-cross with `n: Mutex[Int]` and `l.with_lock(&self.n, ...)`: `Mutex[T]` is a synchronised cell (systems.md §5.3), so `H`'s token and `Relay`'s token are portable. Ported from a `NurseryOn` child (the `Spawn` stack is gone): the forked task and its parent task each ping.
//~ OUTCOME value 2
//~ EVERY value 2
effect E { tail op ping() -> Unit; tail op get() -> Int; }
effect L { tail op log() -> Unit; }
handler H[lk: Lock](n: Mutex[Int]) for E shared {
    tail ping() { lk.with_lock(&self.n, |x: &mut Int| -> Unit { *x = *x +% 1 }) }
    tail get() { lk.with_lock(&self.n, |x: &mut Int| -> Int { *x }) }
}
handler Relay[e: E] for L shared { tail log() { e.ping() } }
fn main[lk: Lock, th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            with h = H[lk](mutex(0)) {
                with l = Relay[h] {
                    with s = Scope[t](t.open()) { s.fork(|| -> Unit { l.log() }); h.ping() }
                };
                atomic_store(&out, h.get(), SeqCst)
            }
        });
        ()
    };
    atomic_load(&out, SeqCst)
}
