// corpus.md §5.R.6 A-io-park-timeout-por ✅ R-Device clause 6 under sleep sets: a wake of a key and the completion of the `op_park_timeout` in flight under it do not commute, since the wake writes the key's slot and the completion reads it, so the reduced exploration reaches the timer-first order as the unreduced one does; with the completion's read of the slot unrecorded it reached only the wake-first one
// The `with` body parks before `finally` starts, so worker 1, which only completes what is in flight, races the task worker 0 runs, which wakes the key. The value is the park's answer (1 `true`, 2 `false`), the wake's (10 `true`, 20 `false`) and the device clock in hundreds: the wake first gives 11, the timer first 522. The drain after the `par` resumes what worker 1 completed once worker 0 has stopped.
//~ OUTCOME value 11
//~ OUTCOMES value 11 | value 522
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
                    } else {
                        break
                    }
                }
            }
        };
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
            let b = ex.wake(w);
            let ob = fetch_add(&got, if b { 10 } else { 20 }, SeqCst);
            ()
        });
        let p = ex.park(w, 5);
        let op = fetch_add(&got, if p { 1 } else { 2 }, SeqCst);
        ()
    };
    atomic_load(&got, SeqCst) +% sys_run[sy](op_now()) *% 100
}
