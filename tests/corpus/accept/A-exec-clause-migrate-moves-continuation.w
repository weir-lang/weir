// corpus.md §5.R.1 A-exec-clause-migrate-moves-continuation ✅ R-Migrate: accepted since in-place migration went (decision 13640): the executor clause's `migrate()` moves only the continuation it holds, never the frames below its `with`, so the resumer's state stays on its thread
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
handler PoolM[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { migrate(); slot_park(self.s, w, k) }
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
// Accepted since decision 13640: `PoolM`'s `park` clause `migrate()`s, which moves only the continuation it holds, at its next resume. The worker that resumes it in `finally` stays on its thread, and so does `finally`'s exclusive `Leave` token: every path ends in an outcome.
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    with ex = PoolM[rx, th](slots[al]()) {
        ex.spawn(|| -> Unit { let w = ex.waker(); ex.wake(w); ex.park(w) });
        ()
    };
    0
}
