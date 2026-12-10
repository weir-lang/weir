// corpus.md §5.P.1 R-bound-spawn-dispatch ❌ R-Bound, R-Migrate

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
// `pub fn go[t: Tasks any](c: &Rc[_] Int)` hands `t` a task reading `**c`; it declares `any` and leaves dispatch undeclared, which a `pub` bound reads as `local` (decision 140), so the body checks. `Exec` (`cross`) does not satisfy that bound (R-Bound at the capability argument; `go`'s body also needs `t: inside(c)` for the task's borrow, R-Bound at its parameter), and `main` holds `c` across the executor's run (R-Migrate, decision 12713). Unchecked, the task reads `c` on another thread (migration monitor, §8.12). (Port from the review's probe pP1.)
//~ ERROR R-Bound @64
//~ ERROR R-Bound @65
//~ ERROR R-Migrate @65
//~ UNCHECKED violation migration
pub fn go[t: Tasks any](c: &Rc[_] Int) -> Unit { t.spawn(|| -> Unit { let x = **c; () }) }
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { let c = rc[al](1); with t = Exec[th](slots[al]()) { go[t](&c) }; destroy c; 1 }
