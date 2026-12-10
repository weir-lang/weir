// corpus.md §5.S.1 R-held-task-reads-self ❌ R-Bound, R-Escape
//~ ERROR R-Escape @50
//~ ERROR R-Bound @55

// Decision 283: a `held` task given in a clause of `H` reads `self.n`; it runs in `Pool`'s `finally`, after `H`'s `with` has ended (object-liveness monitor).
//~ UNCHECKED violation object-liveness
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
effect E { tail op go() -> Unit; }
handler H[ex: Exec, fr: Free](n: Rc[_] Int) for E {
    tail go() { ex.spawn(|| -> Unit { let y = *self.n; event("t") }) }
    finally { let n = self.n; destroy n }
}
fn run[rx: Reactor, th: Threads, al: Alloc, fr: Free]() -> Unit {
    with ex = Pool[rx, th](slots[al]()) {
        with h = H[ex, fr](rc[al](3)) { h.go() };
        ()
    }
}
fn main[rx: Reactor, th: Threads, al: Alloc, fr: Free]() -> Unit { run[rx, th, al, fr]() }
