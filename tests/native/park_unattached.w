// Decision 11702: a wake ends a timed park whatever thread submitted it (systems.md §27.6). One
// task time-parks a key for 10^15 ns (eleven and a half days); another time-parks its own for
// 10 ms, then wakes the first key. Run where no thread can attach a device worker (descriptors
// exhausted, decision 576), each park waits on the submitting thread instead of a worker's timer,
// and the woken one must resume at the wake. `main` answers the park's answer times 10 (1 `true`,
// 2 `false`) plus the wake's (1, 2), plus the milliseconds the executor took times 1000.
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
        slot_drop(self.s)
    }
}
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc, p: Panic]() -> Int {
    let got = atomic(0);
    let t0 = sys_run[sy](op_now());
    with ex = Pool[rx, th](slots[al]()) {
        let w = ex.waker();
        ex.spawn(|| -> Unit {
            let q = ex.park(w, 1000000000000000);
            let o = fetch_add(&got, if q { 10 } else { 20 }, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            let s = ex.park(ex.waker(), 10000000);
            let b = ex.wake(w);
            let o = fetch_add(&got, if b { 1 } else { 2 }, SeqCst);
            ()
        });
        ()
    };
    atomic_load(&got, SeqCst) +% div[p](sys_run[sy](op_now()) -% t0, 1000000) *% 1000
}
