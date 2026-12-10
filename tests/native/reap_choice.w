// Decision 11705: a push chooses a thread that looks for the continuation, or a reaper that passes
// the choice on. Branches 0 and 1 run tasks first; branch 2 waits 2 ms, then reaps first (it runs
// tasks only with nothing in flight). C keeps a timed park in flight; B parks on `wb`; A pauses
// 5 ms (a blocking sleep), wakes `wb`, then polls for B's flag with blocking 1 ms sleeps, and
// finally wakes C. Value 111. B's push chose branch 2, asleep in `slot_reap` and newest on the
// sleeper list, which went back to reaping while branch 0 slept on in `slot_next`.
effect Tasks {
    tail op waker() -> Waker;
    once op park(w: Waker, d: Int) -> Bool;
    once op wait(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Bool;
    tail op pause(d: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, sy: Sys, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker, d: Int) cont k { slot_submit[rx](self.s, w, k, op_park_timeout(d)) }
    once wait(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { slot_wake(self.s, w) }
    tail pause(d: Int) {
        let _ = sys_run[sy](op_timeout(d));
        ()
    }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..3 {
            if i == 2 {
                sys_run[sy](op_timeout(2000000));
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
            } else {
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
            }
        };
        slot_drop(self.s)
    }
}
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc]() -> Int {
    let flag = atomic(0);
    let got = atomic(0);
    with ex = Pool[rx, sy, th](slots[al]()) {
        let wc = ex.waker();
        let wb = ex.waker();
        ex.spawn(|| -> Unit {
            let q = ex.park(wc, 1000000000000000);
            let o = fetch_add(&got, 100, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            ex.wait(wb);
            atomic_store(&flag, 1, SeqCst);
            let o = fetch_add(&got, 10, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            ex.pause(5000000);
            let b = ex.wake(wb);
            loop {
                if atomic_load(&flag, SeqCst) == 1 { break } else { () };
                ex.pause(1000000)
            };
            let c = ex.wake(wc);
            let o = fetch_add(&got, 1, SeqCst);
            ()
        });
        ()
    };
    atomic_load(&got, SeqCst)
}
