// corpus.md §5.K.22 A-answer-cross-spawn-capture-shared-borrow-copy ✅ R-Spawn
// As A-answer-task-capture-shared-borrow, but the clause reads `r` twice, so the answer bound is `copy` and `&R` reaches no interior-mutable storage (kills the arm mutated to `true`, decision 3794). The cross-thread child is a task forked on a `Scope` the clause installs over `main`'s executor; `H` is `shared`, holding no state, since an exclusive clause may not join a scope over an outer executor (R-Loan).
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
//~ OUTCOME value 1
//~ EVERY value 1
effect Y { once op y() -> Unit; }
handler H[al: Alloc, t: Tasks portable migrates cross] for Y shared {
    once y() cont k {
        let r = resume k(());
        let c = r;
        let b = &r;
        with s = Scope[t](t.open()) { s.fork(|| -> Unit { let x = b; () }); () };
        let u = b;
        c
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let v = 0;
    with t = Exec[th](slots[al]()) { v = with c = H[al, t] { c.y(); 1 }; () };
    v
}
