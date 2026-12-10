// corpus.md §5.R.1 R-held-task-callback-own-executor ❌ R-Held, R-Envelope: `f` installs its own executor and forks a task calling `g`; `main`'s closure performs `p.go()`, `fallible`, on a handler it installs, which the task cannot reach: a callback called in a task of an executor its callee installs takes no edge (R-Held clause 8, R-Envelope clause 4; decision 13071)
// Decision 13071's `task_local` (the route table's `port-inside-fallible-fork-view.w`): `f`'s summary says it calls `g` in a task of its own executor, and the closure supplied may take no edge there. The base refused it by `f`'s envelope alone (R-Envelope). Unchecked, `resume` fires.
//~ ERROR R-Envelope @57
//~ ERROR R-Held @57
//~ UNCHECKED violation resume
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec(s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_joined_parked(self.s) {
                let k = slot_take_joined_parked(self.s);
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
effect Op {
    tail op t0() -> Unit;
    once op o1() -> Unit;
    fallible op go() -> Unit;
}
handler H for Op {
    tail t0() { () }
    once o1() cont k { resume k(()) }
    fallible go() { abort(()) }
}
fn run1(g: fn() -> Unit portable) -> Unit { g() }
fn f[al: Alloc](g: fn() -> Unit portable) -> Unit {
    with t = Exec(slots[al]()) { with s = Scope[t](t.open()) { s.fork(|| -> Unit { g() }); () }; () }
}
fn main[al: Alloc]() -> Int {
    with p = H { f[al](|| -> Unit { p.go() }); () };
    0
}
