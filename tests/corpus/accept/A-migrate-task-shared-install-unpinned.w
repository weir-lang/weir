// corpus.md §5.K.157 A-migrate-task-shared-install-unpinned ✅ R-Migrate: a task holds a `shared` handler with no `mut` field, installed in it, and a captured `Int` across `t.yield_now()`, where the executor may move it: what it holds may move (decision 3304)
// The task's pins, not its migration point, decide; with a `mut` field the installation pins the task (R-migrate-task-mut-install-pinned). Ported from A-migrate-pending-child-callback-unpinned, whose moving start inside a callback was a pending child's (the `Spawn` stack is gone).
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
effect Y { linear op y() -> Unit; }
handler K for Y shared { linear y() cont k { resume k(()) } }
fn main[th: Threads, al: Alloc]() -> Int {
    let n = 5;
    with t = Exec[th](slots[al]()) {
        with sc = Scope[t](t.open()) {
            sc.fork(|| -> Unit { with w = K { t.yield_now(); w.y() } });
            sc.fork(|| -> Unit { with w = K { t.yield_now(); w.y() }; let z = n; () });
            ()
        };
        ()
    };
    1
}
