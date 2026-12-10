// corpus.md §5.O.7 R-migrate-callback-held-child ❌ R-Migrate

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
// `fn go[t](r: &Int) -> Int { t.spawn(|| -> Unit { let y = *r; () }); 0 }`, called with `&(*c).v`, where `c` is an `Rc` owned by `main`: the task holds a borrow into the `Rc` and runs on a worker of the migrating `Exec`, so `go` may move the task holding what argument 1 borrows, and the suspension state holds `c` and the task that borrows it (R-Migrate at the call, migration monitor). The task cannot consume `c`, and `go` cannot destroy it while the task runs, so `main` owns the `Rc`. Ported in round r13000 from a `spawn_local` child pending across a callback that suspended on `WorkStealing` (reviewer ReviewPortRejB's `rcborrow-task`).
//~ ERROR R-Migrate @66
//~ UNCHECKED violation migration
struct B: forget copy { v: Int }
fn go[t: Tasks portable migrates cross](r: &Int) -> Int { t.spawn(|| -> Unit { let y = *r; () }); 0 }
fn main[th: Threads, al: Alloc]() -> Int {
    let c = rc[al](B { v: 1 });
    with t = Exec[th](slots[al]()) { let z = go[t](&(*c).v); () };
    destroy c;
    0
}
