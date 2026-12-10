// corpus.md §5.L.11 A-join-resumed-nested-with ✅ A-join-resumed-parent-frames with a second executor inside the resumed body: its own scope's join finishes the inner `with` on whichever strand resumes it, and the outer body still returns into the outer `par` branch's join (decision 577)
// The outer body, resumed by a branch of the outer `finally`'s `par`, installs an inner `Exec` and forks a second task on a scope of it. The inner executor's clauses and `finally` run on that branch, so the outer body's code after the inner `with` (`m = n`) runs there too and returns into the outer branch, which the outer `par` joins before `main` reads `m` (found by the mutation fuzzer, `WEIR_MUT_SEED=1` mutant 1323039, as a race on that read). Formerly A-elsewhere-resumed-nested-with, over nursery children. Value 1 on every path.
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
fn main[th: Threads, al: Alloc]() -> Int {
    let n = 1;
    let m = 0;
    with t = Exec[th](slots[al]()) {
        with s = Scope[t](t.open()) {
            s.fork(|| -> Unit { () });
            ()
        };
        with u = Exec[th](slots[al]()) {
            with s2 = Scope[u](u.open()) {
                s2.fork(|| -> Unit { () });
                ()
            };
            m = n
        };
        m = n
    };
    m
}
