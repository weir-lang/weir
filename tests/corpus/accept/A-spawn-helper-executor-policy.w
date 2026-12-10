// corpus.md §5.F A-spawn-helper-executor-policy ✅ A helper forking tasks that suspend states the executor's policy once (`t: Tasks portable migrates cross`); `Exec` meets it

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
// Adversarial review 2's `fan_out` (decision 636), ported from `n: Spawn cross, io: Io migrates` over `NurseryOn` and `WorkStealing` (the `Spawn` stack is gone): the helper names one executor capability, which the tasks also suspend on, and its written bound keeps the dispatch and the migration the helper exists for.
//~ OUTCOME value ()
//~ TRACE seven, seven
//~ EVERY value ()
fn work[t: Tasks](x: &Int) -> Unit {
    t.yield_now();
    if *x == 7 { event("seven") } else { () }
}
fn fan_out[t: Tasks portable migrates cross](x: &Int) -> Unit {
    with s = Scope[t](t.open()) {
        s.fork(|| -> Unit { work[t](x) });
        s.fork(|| -> Unit { work[t](x) });
    }
}
fn main[th: Threads, al: Alloc]() -> Unit {
    let v = 7;
    with t = Exec[th](slots[al]()) { fan_out[t](&v) }
}
//| fn fan_out(x: &Int) with Spawn cross, Io migrates { Spawn.spawn(|| work(x)); Spawn.spawn(|| work(x)); }
