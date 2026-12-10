// corpus.md §5.R.9 R-group-guard-writes-capture ❌ R-Spawn: an `on_abort` guard in the scope's body writes what a task forked into the scope reads; the guard runs on the abort exit before `finally` joins the task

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
// An abort exit waits for the tasks only at `finally`; the guard is the body's code. Unchecked, the guard's write races with the task's read (`data-race`).
//~ ERROR R-Spawn @76
//~ UNCHECKED violation data-race
struct S: forget { v: Int }
effect Fl {
    fallible op fail() -> Unit;
}
handler F for Fl {
    fallible fail() { abort(7) }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let x = S { v: 0 };
    with t = Exec[th](slots[al]()) {
        let v = with f = F {
            with s = Scope[t](t.open()) {
                s.fork(|| -> Unit { let y = x.v; () });
                t.yield_now();
                f.fail() on_abort { x.v = 1 };
                0
            }
        };
        ()
    };
    x.v
}
