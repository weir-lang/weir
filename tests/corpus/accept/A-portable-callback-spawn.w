// corpus.md §5.V A-portable-callback-spawn ✅ R-Spawn, R-Migrate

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
// `serve` declares `route: fn(Int) -> Int portable`, holds `route` across `t.yield_now()`, and forks a task that calls `route` (roadmap WP4, design decision 47). `serve` runs in a task of `main`'s executor, so the forked task runs beside it. Ported from a `NurseryOn` child (the `Spawn` stack is gone).
//~ OUTCOME value 11
//~ TRACE child, parent
//~ EVERY value 11
pub fn serve[t: Tasks portable migrates cross](route: fn(Int) -> Int within edges {A} portable) -> Int {
    with s = Scope[t](t.open()) {
        s.fork(|| -> Unit {
            let r = route(1);
            event("child")
        });
        t.yield_now();
        event("parent");
        route(10)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let k = 1;
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { atomic_store(&out, serve[t](|x: Int| -> Int { x +% k }), SeqCst) });
        ()
    };
    atomic_load(&out, SeqCst)
}
