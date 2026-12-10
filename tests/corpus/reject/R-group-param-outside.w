// corpus.md §5.R.9 R-group-param-outside ❌ R-Held: a function installs a scope over its executor parameter `t` and its task performs a `linear` op on its parameter `p`, an edge to a handler other than its executor (R-Held clause 8); unchecked it ends in value 1 on its one path, so the refusal is a precision cost of the rule (decision 12996)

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
handler Exec(s: Slots[Unit, once]) for Tasks shared strict cross {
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
            {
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
// Single-thread executor (`inc/exec1t.inc`), which admits an S edge past its `with`; formerly an accept case (R-Held clause 8 × clause 10, `main` installing `p` outside `t`'s `with`).
//~ ERROR R-Held @70
// Unchecked: value 1, no monitor fires.
effect Pause {
    linear op pause() -> Unit;
}
handler Pz for Pause {
    linear pause() cont k { resume k(()) }
}
fn f[t: Tasks portable migrates cross, p: Pause](out: &Atomic[Int]) -> Unit {
    with s = Scope[t](t.open()) {
        s.fork(|| -> Unit { p.pause(); let o = fetch_add(out, 1, SeqCst); () });
        ()
    }
}
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with p = Pz {
        with t = Exec(slots[al]()) {
            f[t, p](&out);
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
