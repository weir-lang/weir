// corpus.md §5.L.11 A-task-resumed-inner-resume-moved ✅ A task of a `cross` executor suspends on the executor inside an inner handler's `resume`, and another worker may run it on a new strand; the task's read after that `resume` returns stays inside its scope's join (decision 2680)
// The task's first `t.yield_now()`, inside `Twice`'s `resume j(())`, made on the task's own strand, is on some paths taken by the other worker, which knows nothing of the clause after `slot_push_ready` and runs it on a new strand (`M::take_up`). Only the frames that hand back to the strand the continuation carries go with it: `Twice`'s `resume` returns to the task's strand, whose read of `*p` the scope's join orders before `x = 2`. Formerly A-elsewhere-resumed-inner-resume-moved, the task a cross-thread nursery child. Value 2 on every path.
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
//~ OUTCOME value 2
//~ EVERY value 2
effect Step { once op step() -> Unit; }
handler Twice[al: Alloc]() for Step { once step() cont j { resume j(()); () } }
fn main[th: Threads, al: Alloc]() -> Int {
    let x = 1;
    let p = &x;
    with t = Exec[th](slots[al]()) {
        with s = Scope[t](t.open()) {
            s.fork(|| -> Unit {
                with st = Twice[al]() { st.step(); t.yield_now(); t.yield_now() };
                if *p == 1 { event("one") } else { event("other") }
            });
            ()
        };
        x = 2
    };
    x
}
