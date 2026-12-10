// corpus.md §5.K.22 A-answer-task-capture-shared-borrow ✅ R-Spawn: a clause forks a task given `b: &R`, a shared borrow of its body's result, and copies `b` after: the task holds its own copy of `b`, and neither writes what the other uses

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
// Decision 13250 (verdict change, R-Spawn clause 19 × R-Held clause 4): as R-answer-cross-spawn-capture-shared-borrow, ported to a task by decision 13152, was refused because the clause names `b` after the fork while the task holds a copy of an `&R` that, `R` not bound `copy`, may reach an `&mut` (`interior_mut_borrow_in`); the task now owns its copy, the clause only copies the borrow, and neither body writes. Value 1, natively too.
//~ OUTCOME value 1
effect Y { once op y() -> Unit; }
handler H[t: Tasks portable migrates cross, al: Alloc] for Y shared cross {
    once y() cont k {
        let r = resume k(());
        let b = &r;
        with s = Scope[t](t.open()) { s.fork(|| -> Unit { let u = b; () }) };
        let u = b;
        r
    }
}
fn main[th: Threads, al: Alloc]() -> Int { with t = Exec[th](slots[al]()) { with c = H[t, al] { c.y(); () } }; 1 }
