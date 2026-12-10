// corpus.md §5.S.1 A-spawn-state-mut-other ✅ R-spawn-state-mut-entered's neighbour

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
// `H` holds `&mut c`. Value 1. R-spawn-state-mut-entered's neighbour: `H` holds `&mut c`, and the forked task reads `b`, a struct it captures by reference (R-Held clause 4). Ported from a `NurseryOn` child (the `Spawn` stack is gone). The parent is a task of `Exec`, so its write runs beside the forked task (an executor's body runs before every task).
//~ OUTCOME value 1
//~ EVERY value 1
struct B0: forget { v: Int }
effect B { tail op bump() -> Unit; }
handler H(mut p: &mut Int) for B { tail bump() { *self.p = 1; } }
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            let b = B0 { v: 0 };
            let c = 0;
            let r = &mut c;
            with h = H(r) {
                with n = Scope[t](t.open()) {
                    n.fork(|| -> Unit { let y = b.v; () });
                    h.bump()
                }
            };
            atomic_store(&out, c, SeqCst)
        });
        ()
    };
    atomic_load(&out, SeqCst)
}
