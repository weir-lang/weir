// corpus.md §5.R.6 A-io-park-timeout-race ✅ R-Device clause 6: two workers race a wake of a key against the timer of `op_park_timeout` parked under it, and each order is an outcome: a wake before the park is kept and the park answers `true`, a wake in flight answers `true` as the park does, and a wake after the timer answers `false` as the park does, the clock moved. Under sleep sets the wake writes the key's slot, which the timer's completion reads, so the reduced exploration reaches every order the unreduced one does
// Worker 0 runs ready tasks first, worker 1 completes what is in flight first. The value is the park's answer (1 `true`, 2 `false`), the wake's (10 `true`, 20 `false`) and the device clock in hundreds. By default worker 0 runs both tasks, the park, then the wake while the timer is in flight (11); worker 1 waking the key before the park gives 21, and worker 1 completing the timer before the wake 522.
//~ OUTCOME value 11
//~ OUTCOMES value 11 | value 21 | value 522
// --- shared setup ---
effect Tasks {
    tail op waker() -> Waker;
    once op park(w: Waker, d: Int) -> Bool;
    tail op wake(w: Waker) -> Bool;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker, d: Int) cont k { slot_submit[rx](self.s, w, k, op_park_timeout(d)) }
    tail wake(w: Waker) { slot_wake(self.s, w) }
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
            let p = ex.park(w, 5);
            let op = fetch_add(&got, if p { 1 } else { 2 }, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            let b = ex.wake(w);
            let ob = fetch_add(&got, if b { 10 } else { 20 }, SeqCst);
            ()
        });
        ()
    };
    atomic_load(&got, SeqCst) +% sys_run[sy](op_now()) *% 100
}
