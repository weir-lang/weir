// `slot_group_cancelled` reads the group of the task the drive steps on this thread
// (`HField::Running`): a task polling it in a `tail` clause, which runs in place, sees its
// scope's cancel at its first poll and ends, while the `with` body, which is no task, sees
// none.
// Replaces tests/native/groups.rs `group_cancelled_is_the_running_tasks`.
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op cancel(g: &Group) -> Unit;
    tail op cancelled() -> Bool;
    once op yield_now() -> Unit;
}
handler Exec(s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail cancel(g: &Group) { slot_group_cancel(self.s, g) }
    tail cancelled() { slot_group_cancelled(self.s) }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    finally {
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
    finally { t.cancel(&self.g); t.join(&self.g); t.close(self.g) }
}

fn main[al: Alloc]() -> Int {
    let spins = atomic(0);
    let body = atomic(0);
    with t = Exec(slots[al]()) {
        with s = Scope[t](t.open()) {
            s.fork(|| -> Unit {
                loop {
                    if t.cancelled() { break } else { let o = fetch_add(&spins, 1, SeqCst); t.yield_now() }
                }
            });
            ()
        };
        if t.cancelled() { let o = atomic_swap(&body, 100, SeqCst); () } else { () }
    };
    atomic_load(&spins, SeqCst) +% atomic_load(&body, SeqCst)
}

//> outcome: value 0
//> trace:
