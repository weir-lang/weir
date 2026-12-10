// corpus.md §5.O.2 A-clause-held-callback-group-forwarder ✅ R-clause-portable-callback-task's written form: the op declares its callback `held` and the handler forwards the perform site's capturing literal to a task of its Δ_inst `Tasks` through a `Group` field, joined in its `finally`
// Decision 3668's property in R-Held clause 1's form: the perform site's literal is judged as a task literal where it is written (R-Held clauses 4 and 8), so its captures (`y`, a portable `Int` local, by value) and edges are checked there, and the clause hands it on with `spawn_in(&self.g, f)` as `Scope` does. What this form cannot write is the reject case's clause, which joins the task before its `resume` (decision 13560). Value 1, trace `child` (the merge read's w6, spikes/r13000-mergeread-a/progs/).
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
//~ TRACE child
effect E { tail op go(f: held fn() -> Unit) -> Unit; }
handler H[t: Tasks portable migrates cross](g: Group) for E shared cross {
    tail go(f: fn() -> Unit) { t.spawn_in(&self.g, f) }
    finally { t.join(&self.g); t.close(self.g) }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Exec[th](slots[al]()) {
        with h = H[t](t.open()) { { let y = 3; h.go(|| -> Unit { let v = y; event("child"); () }) }; () }
    };
    1
}
