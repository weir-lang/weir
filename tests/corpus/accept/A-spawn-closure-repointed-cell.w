// corpus.md §5.S.1 A-spawn-closure-repointed-cell ✅ the neighbour of R-spawn-closure-body-repointed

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
// `r` is re-pointed to `d`, a `Cell`, which no `B` capture can be borrowed into: the closure's write through `r` cannot reach `b`, which its forked task reads (a struct, so the task captures it by reference, R-Held clause 4; the `Int` of the original was captured by value). Value 1. Ported from a `NurseryOn` child (the `Spawn` stack is gone). The parent is a task of `Exec`, so its write runs beside the forked task (an executor's body runs before every task).
//~ OUTCOME value 1
//~ EVERY value 1
struct Cell: forget { v: Int }
struct B: forget { w: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            let b = B { w: 0 };
            let c = Cell { v: 0 };
            let d = Cell { v: 0 };
            let r = &mut c;
            let f = || -> Unit {
                with s = Scope[t](t.open()) {
                    s.fork(|| -> Unit {
                        let y = b.w;
                        ()
                    });
                    r.v = 1;
                    ()
                }
            };
            r = &mut d;
            f();
            atomic_store(&out, c.v +% d.v, SeqCst)
        });
        ()
    };
    atomic_load(&out, SeqCst)
}
