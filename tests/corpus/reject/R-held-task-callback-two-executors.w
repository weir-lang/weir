// corpus.md §5.R.1 R-held-task-callback-two-executors ❌ R-Held: `m` hands its callback `h` to `f` once with `t1` and once with `t2`, so `h` runs in a task of each; `main` passes a closure that waits on `o`, the instance supplied for `t2`, which is not the executor of the task of `t` it also runs in (R-Held clause 8; decision 13071)
// Review ReviewPortableCb2 H1 (`h36`): the call checked the closure against each executor with the other executors' edges removed, a fold that stands only for one task's possible executors; here they are two tasks. The task of `t` runs from `t`'s `finally`, after `o`'s `with` ended. Unchecked, `ambient` fires.
//~ ERROR R-Held @81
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
fn f[t1: Tasks portable migrates cross](g: fn() -> Unit portable) -> Unit {
    with s1 = Scope[t1](t1.open()) {
        s1.fork(|| -> Unit { g() });
        ()
    }
}
fn f2[t1: Tasks portable migrates cross, t2: Tasks portable migrates cross](g1: fn() -> Unit portable, g2: fn() -> Unit portable) -> Unit {
    f[t1](g1);
    f[t2](g2)
}
fn m[t1: Tasks portable migrates cross, t2: Tasks portable migrates cross](h: fn() -> Unit portable) -> Unit { f[t1](h); f[t2](h) }
fn main[al: Alloc]() -> Int {
    let out = atomic(0);
    with t = Exec(slots[al]()) {
        with o = Exec(slots[al]()) {
            m[t, o](|| -> Unit { par_for[o](1, |m: Int| -> Unit { let x = fetch_add(&out, 1, SeqCst); () }) });
            ()
        };
        ()
    };
    atomic_load(&out, SeqCst)
}
