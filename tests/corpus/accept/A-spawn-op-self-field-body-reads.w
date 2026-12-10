// corpus.md §5.L.11 A-spawn-op-self-field-body-reads ✅ R-spawn-op-self-field-finally-body-write with a body that only reads `n` beside the task `finally` forks, and writes it once the `with` has ended (decision 617)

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
// Default path: value 6. `H`'s `finally` opens a scope on the executor `t`, forks a task reading `*self.r`, and resumes the parked body, which reads `n`, inside the scope. Ported from a `NurseryOn` child (the `Spawn` stack is gone).
//~ OUTCOME value 6
//~ EVERY value 6
effect E { once op wait() -> Unit; }
handler H[t: Tasks portable migrates cross](s: Slots[Unit, once], r: &Int) for E shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    finally {
        let q = self.r;
        with ns = Scope[t](t.open()) {
            ns.fork(|| -> Unit { let x = *q; if x == 5 { event("saw5") } else { event("saw0") } });
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else { () }
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let n = 0;
    let m = 0;
    with t = Exec[th](slots[al]()) {
        with e = H[t](slots[al](), &n) {
            e.wait();
            m = n +% 1
        }
    };
    n = 5;
    n +% m
}
