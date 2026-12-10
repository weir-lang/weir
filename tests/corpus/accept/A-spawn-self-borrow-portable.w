// corpus.md §5.L.7 A-spawn-self-borrow-portable ✅ R-Spawn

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
// Neighbour of R-spawn-self-borrow-finally: the field borrows a portable struct, so a task the `finally` forks may read `*self.r` (decision 317). Ported from a `NurseryOn` child (the `Spawn` stack is gone): the `finally` opens a scope on the executor `t`.
//~ OUTCOME value ()
//~ EVERY value ()
struct A: forget {
    v: Int,
}

effect X {
    tail op x() -> Unit;
}

handler G[t: Tasks portable migrates cross](r: &Int) for X shared {
    tail x() { () }
    finally {
        with mzn1 = Scope[t](t.open()) {
            mzn1.fork(|| -> Unit {
                let v = *self.r;
            });
            ()
        };
        ()
    }
}

fn main[th: Threads, al: Alloc]() -> Unit {
    let a = A { v: 1 };
    with t = Exec[th](slots[al]()) {
        with g = G[t](&a.v) { () }
    }
}
