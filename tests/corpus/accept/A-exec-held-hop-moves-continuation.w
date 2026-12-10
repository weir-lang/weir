// corpus.md §5.R.1 A-exec-held-hop-moves-continuation ✅ R-Migrate: decision 137's counter-example, accepted since in-place migration went (decision 13640): `Mig`'s `tail hop()` installs a `WorkStealing` whose S edge moves only the continuation up to its own `with`, so the `par` drive's `Leave` stays on its worker
//~ OUTCOME value 0

// --- shared setup ---
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
effect Stop { fallible op stop() -> Unit; }
handler Leave(tag: Int) for Stop { fallible stop() { abort(()) } }
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once readable(src: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(src)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            with x = Leave(0) {
                loop {
                    if slot_next(self.s) {
                        let k = slot_take(self.s);
                        resume k(());
                        slot_done(self.s)
                    } else if slot_inflight(self.s) > 0 {
                        let n = slot_reap[rx](self.s);
                        ()
                    } else {
                        x.stop()
                    }
                }
            }
        };
        with x = Leave(0) {
            loop {
                if slot_parked(self.s) {
                    let k = slot_take_parked(self.s);
                    cancel k
                } else {
                    x.stop()
                }
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
// Decision 137's counter-example, accepted since decision 13640: a task suspends on `ex` and performs `h.hop()`, whose `tail` clause installs a `WorkStealing` and suspends on it. That handler's S edge moves only its own continuation, up to its `with` inside the clause, so the task's frames, the worker and `finally`'s exclusive `Leave` stay where they are, and every path ends in an outcome.
effect Hop { tail op hop() -> Unit; }
handler Mig for Hop shared { tail hop() { with io = WorkStealing { io.readable() } } }
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    with h = Mig {
        with ex = Pool[rx, th](slots[al]()) {
            ex.spawn(|| -> Unit { h.hop(); let w = ex.waker(); ex.wake(w); ex.park(w) });
            ()
        };
        0
    }
}
