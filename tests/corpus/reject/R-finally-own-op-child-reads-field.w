// corpus.md §5.K.22 R-finally-own-op-child-reads-field ❌ R-Loan, R-Escape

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
// As R-finally-own-op-deferred-child with the task also reading `self.e` itself: it depends on `self.e` both as a capture and through `c`'s clauses, and still after `finally` moves the field out (decision 286). The R-Loan is the capture's borrow of the state the task enters. Object-liveness monitor. (Port from the review's probe pC4.)
//~ ERROR R-Loan @69
//~ ERROR R-Escape @72
//~ UNCHECKED violation object-liveness
struct N: forget { x: Int }
effect Get { tail op get() -> Int; }
handler H[t: Tasks portable migrates cross](e: N) for Get shared cross {
    tail get() { self.e.x }
    finally[c] {
        with s = Scope[t](t.open()) {
            s.fork(|| -> Unit { let a = self.e.x; let b = c.get(); () });
            let m = self.e;
            ()
        }
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { with c = H[t](N { x: 3 }) { let a = c.get(); () } })
    };
    1
}
