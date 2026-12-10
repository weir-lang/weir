// corpus.md §5.R.1 R-held-scope-callback-captures-end ❌ R-Bound: `f` forks through its `Fork` parameter `s` a task calling callback `g`, whose literal captures a block local inside the scope's `with`, which ends before the scope joins: `s: inside(g)` fails (R-Held clause 10; decision 13070)
// Decision 13070 (hole 12942 through a scope, decision 12995's `portable-cb/scope-outer-local-ends-before-join.w`). Unchecked, `cont-capture` fires.
//~ ERROR R-Bound @67
//~ UNCHECKED violation cont-capture
effect Tasks {
    tail op open() -> Group;
    tail op spawn_in(g: &Group, f: held(g) fn() -> Unit) -> Unit;
    linear op join(g: &Group) -> Unit;
    tail op close(g: Group) -> Unit;
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail open() { slot_group(self.s) }
    tail spawn_in(g: &Group, f: fn() -> Unit) { slot_push_ready(self.s, task_in(g, f)) }
    linear join(g: &Group) cont k { slot_group_join(self.s, g, k) }
    tail close(g: Group) { slot_group_close(self.s, g) }
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            par[th] i in 0..2 {
                loop {
                    if slot_next(self.s) {
                        let k = slot_take(self.s);
                        resume k(());
                        slot_done(self.s)
                    } else {
                        break
                    }
                }
            };
            if slot_joined_parked(self.s) {
                let k = slot_take_joined_parked(self.s);
                cancel k
            } else if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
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
fn f[s: Fork](g: fn() -> Unit portable) -> Unit {
    s.fork(|| -> Unit { g() })
}
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Exec[th](slots[al]()) {
        with s = Scope[t](t.open()) {
            {
                let a = atomic(0);
                f[s](|| -> Unit { let o = fetch_add(&a, 1, SeqCst); () });
                ()
            };
            ()
        };
        ()
    };
    0
}
