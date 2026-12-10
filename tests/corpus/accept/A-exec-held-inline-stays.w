// corpus.md §5.R.1 A-exec-held-inline-stays ✅ R-exec-held-inline-migrates with `hop` suspending on `LocalExecutor`, which does not migrate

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
// Value 0 on the default path; no path trips a monitor (4 of 61 end `halt "the executor cancelled the task"`: the extra suspension inside `hop` lets a worker stop while the task runs). Accepted neighbour of R-exec-held-inline-migrates: `h.hop()`'s clause suspends on `LocalExecutor`, which does not migrate, so the task's only migration is its own suspension on `ex`, which moves only the task (R-Held clause 8). No monitor fires on any of the 61 paths; on 4 the extra suspension inside `hop` lets a worker stop while the task still runs, and `finally` cancels it (`halt`, an outcome; the same without decision 137).
//~ OUTCOME value 0
//~ TRACE hop
effect Hop { tail op hop() -> Unit; }
handler Stay for Hop shared { tail hop() { with io = LocalExecutor { io.readable(); event("hop") } } }
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    with h = Stay {
        with ex = Pool[rx, th](slots[al]()) {
            ex.spawn(|| -> Unit { h.hop(); let w = ex.waker(); ex.wake(w); ex.park(w) });
            ()
        };
        0
    }
}
