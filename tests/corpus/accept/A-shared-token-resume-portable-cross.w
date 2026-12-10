// corpus.md §5.L.5 A-shared-token-resume-portable-cross ✅ R-shared-token-pins-resume's neighbour: the executor's own `once` clause keeps only an `Int` across `resume`, so its token is portable and two tasks may perform on it
// Trace `after, after`. A task suspends only on its executor (R-Held clause 8), so the clause that resumes is `Exec`'s own `op`; with an `Rc` kept across `resume` the token pins and the tasks are refused (R-exec-clause-token-pins-resume). Ported from a `NurseryOn` child performing on a `shared` handler outside it (the `Spawn` stack is gone).
//~ OUTCOME value ()
//~ TRACE after, after
//~ EVERY value ()

// --- shared setup ---
effect Tasks {
    once op op() -> Unit;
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
handler Exec[th: Threads, al: Alloc](s: Slots[Unit, once]) for Tasks shared strict cross {
    once op() cont k { let r = 1; resume k(()); let z = r; event("after") }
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
fn main[th: Threads, al: Alloc]() -> Unit {
    with t = Exec[th, al](slots[al]()) {
        with s = Scope[t](t.open()) {
            s.fork(|| -> Unit { t.op() });
            s.fork(|| -> Unit { t.op() });
            ()
        };
        ()
    }
}
