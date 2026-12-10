// corpus.md §5.R.1 R-exec-held-cap-param ❌ R-Escape

// --- shared setup ---
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once readable(src: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(src)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else if slot_inflight(self.s) > 0 {
                    let n = slot_reap[rx](self.s);
                    ()
                } else {
                    break
                }
            }
        };
        loop {
            if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
// A helper given the executor's capability spawns a task that borrows the helper's own local: the helper cannot see the `with`, so a `held` argument may depend on nothing local to it (R-Held). Cont-capture monitor. A task's helper, given the executor's capability, spawns a task that captures the helper's own local: only the caller's `with` shows how long the task may run, so nothing local to the function may be captured (R-Held via R-Escape).
//~ ERROR R-Escape @50
//~ UNCHECKED violation cont-capture
struct B: forget { v: Int }
fn go[ex: Exec]() -> Unit {
    let b = B { v: 5 };
    ex.spawn(|| -> Unit { let r = &b; let v = r.v; () })
}
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    with ex = Pool[rx, th](slots[al]()) { ex.spawn(|| -> Unit { go[ex]() }) };
    0
}
