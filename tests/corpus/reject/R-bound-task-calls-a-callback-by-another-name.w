// corpus.md §5.S.2 R-bound-task-calls-a-callback-by-another-name ❌ R-Bound: the task calls `g`, a local that `f` bound to its callback, so what the callback captures must be there until the executor ends
//~ ERROR R-Bound @56
//~ UNCHECKED violation cont-capture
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
fn f[s: Fork](g: fn() -> Unit portable) -> Unit {
    let g = g;
    s.fork(|| -> Unit { g() })
}
fn main[al: Alloc]() -> Int {
    with t = Exec(slots[al]()) { with s = Scope[t](t.open()) { { let a = atomic(0); f[s](|| -> Unit { let o = atomic_load(&a, SeqCst); () }); () }; () }; () };
    0
}
