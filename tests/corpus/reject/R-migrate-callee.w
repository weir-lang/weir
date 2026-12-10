// corpus.md §5.F R-migrate-callee ❌ R-Bound (R-Migrate(strict) inside `helper` before decision 120: the body's need is now the bound `t: Tasks any`, and the task's call supplying the migrating `Exec` is R-Bound)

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
// Through summary(helper): `helper` holds an `Rc` across `t.yield_now()`, so its inferred bound refuses a migrating `Tasks`, which the task's call supplies.
//~ ERROR R-Bound @64
//~ UNCHECKED violation migration
fn helper[t: Tasks, alloc: Alloc, fr: Free]() -> Unit { let c = rc[alloc](1); t.yield_now() on_abort { destroy c }; let x = *c; destroy c; () }
fn main[th: Threads, alloc: Alloc, fr: Free]() -> Unit {
    with t = Exec[th](slots[alloc]()) { t.spawn(|| -> Unit { helper[t, alloc, fr]() }) }
}
//| fn helper() with Tasks { let c = Rc::new(1); yield_now(); drop(c) }
//| with t = pool(threads()) { t.spawn(|| helper()); }
