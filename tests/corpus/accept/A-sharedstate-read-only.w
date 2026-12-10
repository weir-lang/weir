// corpus.md §5.R.6 A-sharedstate-read-only ✅ R-SharedState: a `shared` handler that declares no `mut` field and only reads its state has a portable token (Claims probe p5_read)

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
// `Count(n: Int)` declares no `mut` field and its clause only reads `self.n`: the token is portable by the declaration, so a task may capture it beside its parent task (R-SharedState clause 4, R-ShareCap clause 1; decision 647). Value 0. Ported from a `NurseryOn` child (the `Spawn` stack is gone).
//~ OUTCOME value 0
//~ EVERY value 0
effect Counter { tail op tick() -> Int; }
handler Count(n: Int) for Counter shared {
    tail tick() { self.n }
}
fn worker[c: Counter]() -> Unit { let x = c.tick(); }
fn main[th: Threads, al: Alloc]() -> Int {
    with c = Count(0) {
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit {
                with s = Scope[t](t.open()) {
                    s.fork(|| -> Unit { worker[c]() });
                    worker[c]();
                }
            });
            ()
        };
        0
    }
}
//| use std::task::{Pool, Scope};
//| effect Counter { fn tick() -> Int; }
//| handler Count(n: Int): shared for Counter {
//|     fn tick() { self.n }
//| }
//| fn worker() with Counter { let x = tick(); }
//| fn main() -> Int with Alloc, Reactor, Sys, Threads {
//|     with Count(0) {
//|         with Pool(slots(), 2, atomic(false)) {
//|             with Scope(open()) {
//|                 fork(|| { worker() });
//|                 worker();
//|             }
//|         };
//|         0
//|     }
//| }
