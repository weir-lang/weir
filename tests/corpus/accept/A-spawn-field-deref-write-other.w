// corpus.md §5.S.1 A-spawn-field-deref-write-other ✅ R-spawn-field-deref-write-beside's neighbour: `s.r` borrows `c`, which the task does not read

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
// `*s.r = 1` lands on what `s.r` borrows, `c`; the forked task reads `b`, a struct it captures by reference (R-Held clause 4), so nothing races (decision 1101). Value 1. Ported from a `NurseryOn` child (the `Spawn` stack is gone). The parent is a task of `Exec`, so its write runs beside the forked task (an executor's body runs before every task).
//~ OUTCOME value 1
//~ EVERY value 1
struct P: forget { r: &mut Int }
struct B: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            let b = B { v: 0 };
            let c = 0;
            let s = P { r: &mut c };
            with n = Scope[t](t.open()) {
                n.fork(|| -> Unit {
                    let y = b.v;
                    ()
                });
                *s.r = 1;
                ()
            };
            atomic_store(&out, c, SeqCst)
        });
        ()
    };
    atomic_load(&out, SeqCst)
}
