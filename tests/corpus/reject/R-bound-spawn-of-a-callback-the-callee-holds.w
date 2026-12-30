// corpus.md §5.K.208 R-bound-spawn-of-a-callback-the-callee-holds ❌ R-Bound: `f` spawns a task that calls `g`, and is given a closure that borrows `a`, made inside the executor's `with`
// Found by breaking the self-hosted check: without what `Rows::tied` (row.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Bound @28
//~ UNCHECKED outcome
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;}
handler Exec(s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        slot_drop(self.s)
    }
}
fn f[t: Tasks portable migrates cross](g: fn() -> Unit portable) -> Unit {
    t.spawn(|| -> Unit { g() })
}
fn main[al: Alloc]() -> Int {
    with t = Exec(slots[al]()) {
        let a = atomic(0);
        let c = || -> Unit { let x = fetch_add(&a, 1, SeqCst);};
        f[t](c);};
    0
}
