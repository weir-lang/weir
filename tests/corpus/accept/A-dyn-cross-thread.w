// corpus.md §5.W.18 A-dyn-cross-thread ✅ R-Dyn: a `dyn` box is portable, so a task calls it through a borrow (trace `y, y, y`)
// The box captures only another box and copies, and its capabilities are supplied by the task's own call, so nothing in it belongs to the thread that made it (R-Dyn clause 3; found by the mutation fuzzer, whose migration monitor had kept a creator thread for boxes). The task is forked on a `Scope` over `main`'s two-worker executor.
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
//~ OUTCOME value 0
//~ EVERY value 0
//~ TRACE y, y, y
effect Ys { linear op yld(x: Int) -> Unit; }
handler Sum(acc: Int) for Ys { linear yld(x: Int) cont k { event("y"); resume k(()) } }
fn wrapper[al: Alloc](inner: Box[_] dyn fn[g: Ys any, a: Alloc {alloc: tail} portable](Int) -> Unit) -> Box[_] dyn fn[g: Ys any, a: Alloc {alloc: tail} portable](Int) -> Unit {
    dyn[al] fn[g: Ys any, a: Alloc {alloc: tail} portable] |x: Int| -> Unit { g.yld(x); inner[g, a](x +% 1) }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int {
    let base = dyn[al] fn[g: Ys any, a: Alloc {alloc: tail} portable] |x: Int| -> Unit { g.yld(x) };
    let f = wrapper[al](wrapper[al](base));
    with t = Exec[th](slots[al]()) {
        with n = Scope[t](t.open()) {
            n.fork(|| -> Unit {
                with g = Sum(0) { f[g, al](1) };
            });
            ()
        }
    };
    destroy f;
    0
}
