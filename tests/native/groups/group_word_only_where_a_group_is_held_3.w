// A program with groups is one that writes `task_in` and installs a handler with a `Group`
// field (`tasks::Groups`): an executor whose `spawn_in` writes `task_in` but whose program
// opens no scope (std::task's `Pool` in a program that only spawns) lays out the 48-byte task
// header and no group leave, while the same program opening one scope has the 56-byte header
// and leaves.
// Replaces tests/native/groups.rs `group_word_only_where_a_group_is_held`.
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
    once op yield_now() -> Unit;
    tail op cancelled() -> Bool;
}
handler Exec(s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail cancelled() { slot_group_cancelled(self.s) }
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
    finally { t.join(&self.g); t.close(self.g) }
}

fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec(slots[al]()) {
        t.spawn(|| -> Unit { t.yield_now(); let o = fetch_add(&out, 1, SeqCst); () });
        with s = Scope[t](t.open()) { s.fork(|| -> Unit { let o = fetch_add(&out, 1, SeqCst); () }) }
    };
    atomic_load(&out, SeqCst)
}

//> outcome: value 2
//> trace:
