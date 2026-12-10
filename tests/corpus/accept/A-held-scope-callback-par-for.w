// corpus.md §5.R.1 A-held-scope-callback-par-for ✅ R-Held: a parallel-for helper opens its own `Scope` and forks a task per item calling its callback parameter `g`: the scope joins before `par_for` returns, so the callback may capture a local of the executor's `with` (R-Held clauses 5, 6; decision 13070)
// Why a task may call a callback parameter at all (spikes/r13000-portcb/feature.md): the library form of a parallel loop over a caller's code. `a` sums 0, 1 and 2. Value 3.
//~ OUTCOME value 3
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
fn par_for[t: Tasks portable migrates cross](n: Int, g: fn(Int) -> Unit portable) -> Unit {
    with s = Scope[t](t.open()) {
        let i = 0;
        loop {
            if i < n {
                let j = i;
                s.fork(|| -> Unit { g(j) });
                i = i +% 1
            } else {
                break
            }
        };
        ()
    }
}
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec(slots[al]()) {
        let a = atomic(0);
        par_for[t](3, |k: Int| -> Unit { let o = fetch_add(&a, k, SeqCst); () });
        let o = fetch_add(&out, atomic_load(&a, SeqCst), SeqCst);
        ()
    };
    atomic_load(&out, SeqCst)
}
