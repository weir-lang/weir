// corpus.md §5.R.1 R-held-scope-callback-aborts ❌ R-Held: a task forked by `f` calls callback `g`, which performs `p.go()`, `fallible`, on a handler `main` installs between the executor and the scope: `g` outlives the join, but a callback a task calls takes edges only to the task's executor (R-Held clause 8, R-Envelope clause 4; decision 13071)
// Decision 13071 (hole, found by this stream's route table, `spikes/r13000-portcb/routes/port-between-fallible-fork-param.w`). The abort leaves the task past its base; the task's own edges were checked, a callback's went to `Eff::calls`. `f` now exports that it calls `g` in a task of `s`, and `main` checks the literal's edges against the instance it supplies for `s` (`Scope`, whose tasks are `t`'s). Unchecked, `resume` fires.
//~ ERROR R-Held @58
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
fn f[s: Fork](g: fn() -> Unit portable) -> Unit {
    s.fork(|| -> Unit { g() })
}
fn main[al: Alloc]() -> Int {
    with t = Exec(slots[al]()) {
        with p = H {
            with s = Scope[t](t.open()) {
                f[s](|| -> Unit { p.go() });
                ()
            };
            ()
        };
        ()
    };
    0
}
