// corpus.md §5.K.147 A-spawn-child-with-shadows-cap ✅ R-Loan: a forked task's own `with c = HP(&n)` binds a capability of its body, no capture of the enclosing `c`, whose instance holds `&n`: handing the task over is fine, for the shadowed spelling as for its renamed twin (`d`) (decision 7746; value 0)
// The task's `c` is bound by its `with` (`check::free_names`), so its literal captures `n` but neither the enclosing `c` nor the instance holding `&n`; naming the outer `c` is R-Spawn (R-task-shadows-cap-outer-captured). Before decision 7746 the literal captured the outer `c` (from mutant 16523 of the round r7600 records, spikes/r7600-records/witnesses/mutant-16523.w). Ported from `Nursery` children (the `Spawn` stack is gone): `n` is a struct read by both tasks, since a task captures an `Int` by value and its write would race the outer instance's borrow.
//~ OUTCOME value 0
//~ EVERY value 0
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
struct N: forget { v: Int }
effect Poke { tail op poke() -> Int; }
handler HP(h: &N) for Poke { tail poke() { self.h.v } }
fn main[th: Threads, al: Alloc]() -> Int {
    let n = N { v: 0 };
    with t = Exec[th](slots[al]()) {
        with c = HP(&n) {
            with sc = Scope[t](t.open()) {
                sc.fork(|| -> Unit { let w = with c = HP(&n) { c.poke() }; () });
                sc.fork(|| -> Unit { let w = with d = HP(&n) { d.poke() }; () });
                ()
            };
            ()
        }
    };
    n.v
}
