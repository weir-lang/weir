// corpus.md §5.L.7 A-spawn-guard-reads-capture ✅ A guard that runs beside a task may read what the task reads and write what it does not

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
// As R-spawn-guard-own-child-write, with the guard reading `i` and writing `j` (decision 306). The guard runs where `c.throw` aborts the guarded block, inside the scope, so beside the forked task. `i` is a struct, so the task captures it by reference (R-Held clause 4). Ported from a `NurseryOn` child whose own abort was the guard's (the `Spawn` stack is gone; a task's abort never crosses its hand-over). The parent is a task of `Exec`, so its write runs beside the forked task (an executor's body runs before every task).
//~ OUTCOME value 1
//~ EVERY value 1
handler Catch for Throw { raise throw(m: Str) { () } }
struct I: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit {
            let i = I { v: 0 };
            let j = 0;
            with c = Catch {
                with n = Scope[t](t.open()) {
                    { n.fork(|| -> Unit { let y = i.v; () }); c.throw("x") } on_abort {
                        j = i.v +% 1;
                    };
                    ()
                }
            };
            atomic_store(&out, i.v +% j, SeqCst)
        });
        ()
    };
    atomic_load(&out, SeqCst)
}
