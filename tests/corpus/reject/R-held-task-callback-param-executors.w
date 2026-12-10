// corpus.md §5.R.1 R-held-task-callback-param-executors ❌ R-Held: `f` calls `g` in tasks of its two capability parameters, and `m` passes a closure performing `p.o1()`, `once`, on its own capability parameter `p`: all three share one level, so the closure must be checked against each executor apart, where `p` is neither (R-Held clause 8; decision 13071)
// Review ReviewPortableCb2 H1 (`h40`), the original hole's `once`-between shape through parameters. Unchecked, `ambient` fires.
//~ ERROR R-Held @79
//~ UNCHECKED violation ambient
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
// `m`'s capability parameters share one level: `f` calls `g` in tasks of both executors, so the
// check against each drops the other's level, the parameters' level, and with it the edge to `p`.
fn f[t1: Tasks portable migrates cross, t2: Tasks portable migrates cross](g: fn() -> Unit portable) -> Unit {
    with s1 = Scope[t1](t1.open()) {
        s1.fork(|| -> Unit { g() });
        ()
    };
    with s2 = Scope[t2](t2.open()) {
        s2.fork(|| -> Unit { g() });
        ()
    }
}
fn m[t1: Tasks portable migrates cross, t2: Tasks portable migrates cross, p: Op]() -> Unit {
    f[t1, t2](|| -> Unit { p.o1() })
}
fn main[al: Alloc]() -> Int {
    with t = Exec(slots[al]()) {
        with o = Exec(slots[al]()) {
            with p = H {
                m[t, o, p]();
                ()
            };
            ()
        };
        ()
    };
    0
}
