// corpus.md §5.O.2 R-clause-portable-callback-task-limited-edge ❌ R-Envelope: A-clause-portable-callback-task-limited's perform site supplies a closure that suspends to `HY`, installed between the executor and the perform site, for the callback the op declares `within edges {} portable` (decision 13746)
// The clause relies on the declared limit where its task calls the callback (R-Held clause 8), so the perform site is held to it (R-Envelope clauses 1, 12): the closure's {A, S} is refused there, the edge decision 13071's hole took. Unchecked, `ambient` fires where the task, run by the executor outside `HY`, performs `y`.
//~ ERROR R-Envelope @69
//~ UNCHECKED violation ambient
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
effect E { once op go(f: fn() -> Int within edges {} portable) -> Unit; }
handler H[t: Tasks portable migrates cross] for E shared {
    once go(f: fn() -> Int portable) cont k { with s = Scope[t](t.open()) { s.fork(|| -> Unit { let v = f(); event("child"); () }) on_abort { cancel k }; () }; resume k(()) }
}
effect Y { once op y() -> Int; }
handler HY for Y { once y() cont k { resume k(1) } }
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Exec[th](slots[al]()) {
        with z = HY { with h = H[t] { h.go(|| -> Int { z.y() }) } }
    };
    1
}
