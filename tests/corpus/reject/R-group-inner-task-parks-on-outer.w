// corpus.md §5.R.9 R-group-inner-task-parks-on-outer ❌ R-Held: a task of a one-thread executor's scope parks on the outer executor through a `linear` op, an edge to a handler other than its executor (R-Held clause 8); unchecked it ends in value 1 on its one path, so the refusal is a precision cost of the rule (decision 12996)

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
handler Exec2(s: Slots[Unit, once]) for Tasks shared strict cross {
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
effect TasksL {
    tail op lwaker() -> Waker;
    linear op lpark(w: Waker) -> Unit;
}
handler ExecL(s: Slots[Unit, linear]) for TasksL shared strict cross {
    tail lwaker() { slot_new(self.s) }
    linear lpark(w: Waker) cont k { slot_park(self.s, w, k) }
    finally {
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };
        if slot_joined_parked(self.s) {
            let k = slot_take_joined_parked(self.s);
            resume k(())
        } else if slot_parked(self.s) {
            let k = slot_take_parked(self.s);
            resume k(())
        } else {
            ()
        };
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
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
// Formerly an accept case, the fifth reading's kill program for `group_of`'s table guard: the parked continuation begins with the outer body's frame, then the inner executor's task frame, of the inner table's group 0. tests/cli.rs runs it unchecked and pins value 1 (decision 12996).
//~ ERROR R-Held @130
// Unchecked: value 1, no monitor fires.
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with t1 = ExecL(slots[al]()) {
        let w = t1.lwaker();
        with t2 = Exec2(slots[al]()) {
            with s = Scope[t2](t2.open()) {
                s.fork(|| -> Unit { t1.lpark(w); let o = fetch_add(&out, 1, SeqCst); () });
                ()
            };
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
