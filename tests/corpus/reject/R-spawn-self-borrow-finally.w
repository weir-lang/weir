// corpus.md §5.L.7 R-spawn-self-borrow-finally ❌ R-Migrate
// A `shared` handler's `finally` forks a task that reads `*self.r`, and the `with` installs it as `G(&a.v)` with `a` affine. Found by the mutation fuzzer (`stmt-spawn > var-rename > expr-replace` on R-migrate-finally-field-borrow, decision 317). `G`'s body instance publishes that `finally` hands `*self` to a task (`self_held`), and the `with` checks what the fields borrow, as a call checks a callee's borrow parameter (`holds_params`): it reaches non-portable `a`, R-Migrate at the `with` (decision 334; before it, R-Spawn in the recheck of `finally` at the `with`, with `*self` carrying the constructor arguments' storage).
//~ ERROR R-Migrate @82
//~ UNCHECKED violation migration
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
struct A: forget affine {
    v: Int,
}

effect X {
    tail op x() -> Unit;
}

handler G[t: Tasks portable migrates cross](r: &Int) for X shared {
    tail x() { () }
    finally {
        with s = Scope[t](t.open()) {
            s.fork(|| -> Unit { let v = *self.r; () });
            ()
        };
        ()
    }
}

fn main[th: Threads, al: Alloc]() -> Unit {
    let a = A { v: 1 };
    with t = Exec[th](slots[al]()) { with g = G[t](&a.v) { () } }
}
