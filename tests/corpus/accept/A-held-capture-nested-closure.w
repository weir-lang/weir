// corpus.md §5.K.22 A-held-capture-nested-closure ✅ A task reads the copy local `v` only inside a closure it creates: the interpreter's capture set walks nested scopes, so the task holds `v` by value (decision 279; value 5)

// --- shared setup ---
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
// The task's body names `v` only inside the closure `f`; R-Held takes it by value, and so must the interpreter, or the task reads the body's cell after it ended (cont-capture).
//~ OUTCOME value 5
//~ EVERY value 5
//~ TRACE ran
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    with ex = Pool[rx, th](slots[al]()) {
        let v = 1;
        ex.spawn(|| -> Unit { let f = || -> Int { v +% 1 }; let w = f(); event("ran") });
        ()
    };
    5
}
