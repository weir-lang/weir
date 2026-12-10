// corpus.md §5.R.6 A-io-park-timeout ✅ R-Device clauses 6 and 7, §4 device clock: `op_park_timeout(d)` under `slot_submit` answers `false` when its timer completes, the device clock moving by `d`, and `true` when a wake reaches its key first, the clock unmoved; a wake of the key after the timer answers `false`. A stop requests the cancel, which the device may grant
// One worker runs the tasks in turn, so the default path is fixed: the park nothing wakes answers `false` (1) at clock 1; a task readied before the second park wakes its key (`true`, 10) and the park answers `true` (100) with the clock still 1 (1000); the third park times out (`false`, 10000) and a wake of its spent key answers `false` (100000) at clock 11 (1000000); the stop's cancel request loses to the completion (`false`, 10000000), the clock ending at 1011. On the path where the device grants it, the fourth park's task unwinds through its guard (30000000) and its 1000 ns never pass.
//~ OUTCOME value 1011011111111
//~ OUTCOMES value 1011011111111 | value 11031111111
// --- shared setup ---
effect Tasks {
    tail op waker() -> Waker;
    once op park(w: Waker, d: Int) -> Bool;
    tail op wake(w: Waker) -> Bool;
    tail op stop(w: Waker) -> Unit;
    tail op now() -> Int;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, sy: Sys, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker, d: Int) cont k { slot_submit[rx](self.s, w, k, op_park_timeout(d)) }
    tail wake(w: Waker) { slot_wake(self.s, w) }
    tail stop(w: Waker) { slot_cancel[rx](self.s, w) }
    tail now() { sys_run[sy](op_now()) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..1 {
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

// --- case ---
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc]() -> Int {
    let got = atomic(0);
    with ex = Pool[rx, sy, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            let a = ex.park(ex.waker(), 1);
            let o1 = fetch_add(&got, if a { 2 } else { 1 }, SeqCst);
            let w2 = ex.waker();
            ex.spawn(|| -> Unit {
                let b = ex.wake(w2);
                let ob = fetch_add(&got, if b { 10 } else { 20 }, SeqCst);
                ()
            });
            let c = ex.park(w2, 100);
            let o2 = fetch_add(&got, if c { 100 } else { 200 }, SeqCst);
            let o3 = fetch_add(&got, if ex.now() == 1 { 1000 } else { 2000 }, SeqCst);
            let w3 = ex.waker();
            let d = ex.park(w3, 10);
            let o4 = fetch_add(&got, if d { 20000 } else { 10000 }, SeqCst);
            let e = ex.wake(w3);
            let o5 = fetch_add(&got, if e { 200000 } else { 100000 }, SeqCst);
            let o6 = fetch_add(&got, if ex.now() == 11 { 1000000 } else { 2000000 }, SeqCst);
            let w4 = ex.waker();
            ex.spawn(|| -> Unit { ex.stop(w4) });
            let f = ex.park(w4, 1000) on_abort { let oa = fetch_add(&got, 30000000, SeqCst); () };
            let o7 = fetch_add(&got, if f { 20000000 } else { 10000000 }, SeqCst);
            ()
        });
        ()
    };
    atomic_load(&got, SeqCst) +% sys_run[sy](op_now()) *% 1000000000
}
