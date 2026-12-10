// corpus.md §5.L.11 R-spawn-op-self-field-clause-body-write ❌ R-Loan, R-Spawn
// A clause, not `finally`: `Own`'s and `Inst`'s `wait` clauses fork a task reading `*self.r` into a scope over the executor they are given and resume inside the scope's block, so the task is joined only after the `resume`. Each body writes what the field borrows after its perform, `Inst`'s inside nested `with`s (decision 617): the write ends the instance's loan (R-Loan) and is R-Spawn beside the task, a live cross-thread child (R-Spawn clause 21, decision 13231). The executor's body suspended on the executor first. Data-race monitor.
//~ ERROR R-Loan @90
//~ ERROR R-Spawn @92
//~ ERROR R-Loan @94
//~ ERROR R-Spawn @98
//~ UNCHECKED violation data-race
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
struct S: forget { v: Int }
effect E { once op wait() -> Unit; }
effect F { tail op poke() -> Unit; }
handler G for F shared { tail poke() { () } }
handler Own[t: Tasks portable migrates cross, al: Alloc](r: &Int) for E shared strict cross {
    once wait() cont k {
        with g = Scope[t](t.open()) {
            g.fork(|| -> Unit { let x = *self.r; if x == 5 { event("saw5") } else { event("saw0") } });
            resume k(())
        }
    }
}
handler Inst[sp: Tasks portable migrates cross, al: Alloc](r: &Int) for E shared strict cross {
    once wait() cont k {
        let q = self.r;
        with g = Scope[sp](sp.open()) {
            g.fork(|| -> Unit { let x = *q; if x == 5 { event("inst5") } else { event("inst0") } });
            resume k(())
        }
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let n = S { v: 0 };
    let m = S { v: 0 };
    with t = Exec[th](slots[al]()) {
        t.yield_now();
        with e = Own[t, al](&n.v) {
            e.wait();
            n.v = 5
        };
        with i = Inst[t, al](&m.v) {
            with g = G {
                i.wait();
                g.poke();
                with h = G { h.poke(); m.v = 5 }
            }
        }
    };
    n.v +% m.v
}
