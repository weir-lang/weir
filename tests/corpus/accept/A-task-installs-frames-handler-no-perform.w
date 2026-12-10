// corpus.md §5.F A-task-installs-frames-handler-no-perform ✅ R-Spawn: a task installs `Lp[t]`, a handler whose clause takes frames from the exclusive `t`, and performs nothing on it: the installation enters no instance, so the task never runs `t`'s clauses (value 1)
// Decision 7610: naming `t` in an installation's capability list is no use of it (R-Loan clause 1); only a perform on the installed `k` would enter `t` (clause 2; R-task-installs-frames-handler-performs). Ported from A-spawn-child-installs-nursery-no-spawn, whose child installed a `NurseryOn[t]` (the `Spawn` stack is gone); `Lp`'s non-tail `resume` takes frames from its `Alloc` as the nursery did.
//~ OUTCOME value 1
//~ EVERY value 1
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
handler Trace[up: Alloc](tag: Int) for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
effect Y { linear op y() -> Unit; }
handler Lp[fa: Alloc] for Y { linear y() cont k { let r = resume k(()); r } }
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Trace[al](0) {
        with ex = Exec[th](slots[al]()) {
            with s = Scope[ex](ex.open()) {
                s.fork(|| -> Unit { with k = Lp[t] { () }; () });
                ()
            };
            ()
        };
        1
    }
}
