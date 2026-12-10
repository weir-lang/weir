// corpus.md §5.R.6 A-io-park-timeout-stop-race ✅ R-Device clauses 6 and 7: a wake that answers `true` completes the timed park in flight under its key, so a cancel requested before or after it is not granted, and the woken waiter resumes; only a cancel the device grants before the wake unwinds the waiter, whose key the wake then finds used
// Three tasks park on a key, stop it (`slot_cancel`) and wake it. The value is the park's answer (1 `true`, 2 `false`, 3 cancelled), the wake's (10 `true`, 20 `false`) and the device clock in hundred-thousands: no path pairs a wake answering `true` with a cancelled park (13), with sleep sets or without.
//~ OUTCOME value 11
//~ OUTCOMES value 11 | value 21 | value 23 | value 500022
// --- shared setup ---
effect Tasks {
    tail op waker() -> Waker;
    once op park(w: Waker, d: Int) -> Bool;
    tail op wake(w: Waker) -> Bool;
    tail op stop(w: Waker) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker, d: Int) cont k { slot_submit[rx](self.s, w, k, op_park_timeout(d)) }
    tail wake(w: Waker) { slot_wake(self.s, w) }
    tail stop(w: Waker) { slot_cancel[rx](self.s, w) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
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
            } else {
                loop {
                    if slot_inflight(self.s) > 0 {
                        let n = slot_reap[rx](self.s);
                        ()
                    } else if slot_next(self.s) {
                        let k = slot_take(self.s);
                        resume k(());
                        slot_done(self.s)
                    } else {
                        break
                    }
                }
            }
        };
        slot_drop(self.s)
    }
}

// --- case ---
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc]() -> Int {
    let got = atomic(0);
    with ex = Pool[rx, th](slots[al]()) {
        let w = ex.waker();
        ex.spawn(|| -> Unit {
            let p = ex.park(w, 5) on_abort { let oa = fetch_add(&got, 3, SeqCst); () };
            let op = fetch_add(&got, if p { 1 } else { 2 }, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit { ex.stop(w) });
        ex.spawn(|| -> Unit {
            let b = ex.wake(w);
            let ob = fetch_add(&got, if b { 10 } else { 20 }, SeqCst);
            ()
        });
        ()
    };
    atomic_load(&got, SeqCst) +% sys_run[sy](op_now()) *% 100000
}
