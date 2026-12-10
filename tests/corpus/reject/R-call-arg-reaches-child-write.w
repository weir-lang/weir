// corpus.md §5.K.33 R-call-arg-reaches-child-write ❌ R-Loan, R-Spawn: `f(&s)` hands on what a forked task writes through `m`

// --- shared setup ---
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
// --- case ---
// (kills `src/check/calls.rs:608:16: delete ! in Checker<'p>::handed`) a live task is a writer even when no argument is, so the arguments' reach is computed and meets the task's write of `s`. The scope's body yields after forking, so its call runs beside the task. Unchecked: `data-race`.
//~ ERROR R-Spawn @72
//~ ERROR R-Loan @74
//~ UNCHECKED violation data-race
struct S: forget { v: Int }
fn f(s: &Int) -> Int { *s }
fn main[th: Threads, a: Alloc]() -> Int {
    let s = S { v: 0 };
    with t = Exec[th](slots[a]()) {
        with ns = Scope[t](t.open()) {
            let m = &mut s.v;
            ns.fork(|| -> Unit { *m = 1; });
            t.yield_now();
            let k = f(&s.v);
            ()
        }
    };
    s.v
}
