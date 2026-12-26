// The group halts a checked program reaches beside the corpus' (a group of another table, a
// close with a task live: `A-group-other-table-halts`, `A-group-close-without-join-halts`),
// each with the interpreter's message (the differential compares the outcome line): a `cancel`
// of a join's continuation the worker took, and the sweep's take with no task of a joined group
// parked.
// Replaces tests/native/groups.rs `group_halts_match_the_interpreter`.
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;

}
handler Exec(s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }

    finally {
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };
        let k = slot_take_joined_parked(self.s);
        cancel k;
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
    with t = Exec(slots[al]()) {
        with s = Scope[t](t.open()) { () }
    };
    0
}

//> outcome: halt "`slot_take_joined_parked` with no task of a joined group parked"
//> trace:
