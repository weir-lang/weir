// corpus.md §5.L.17 A-clause-param-portable-from-op-task-limited ✅ R-Envelope: R-clause-param-portable-from-op-task with the op declaring its callback `within edges {} portable`: the clause runs it in a task forked on a scope it installs, passing it a value of its own, and joins before its `resume` (decision 13746)
// The perform site is held to the declared limit (R-Envelope clauses 1, 12), so the clause may rely on it: a callback that takes no edge may run in a task of any executor (R-Held clause 8), and the clause admits exactly the declared {} for it (clause 11). Value `()` on every path (42 explored).
//~ OUTCOME value ()
//~ EVERY value ()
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
effect Route { once op call_route(r: fn(Int) -> Int within edges {} portable) -> Unit; }
handler HRoute[t: Tasks portable migrates cross] for Route shared {
    once call_route(r: fn(Int) -> Int) cont k {
        with s = Scope[t](t.open()) { s.fork(|| -> Unit { let v = r(1); () }) on_abort { cancel k }; () };
        resume k(())
    }
}
fn main[th: Threads, al: Alloc]() -> Unit {
    with t = Exec[th](slots[al]()) {
        with rt = HRoute[t] {
            rt.call_route(|x: Int| -> Int { x +% 1 })
        }
    }
}
