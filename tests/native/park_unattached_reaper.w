// Decision 11706: an unattached timed park (its submitter could not attach a worker) whose only
// reaper owns a worker: branch 1 (no worker, descriptors exhausted) takes the task, parks 20 ms,
// and leaves on "none"; branch 0 (main, with a worker since its `Solo` nap) reaps. Nothing wakes
// the park, so its timer answers: value 2 (1 if it were woken). The reaper's kernel wait had no
// bound, so the park never fell due.
effect Tasks {
    tail op waker() -> Waker;
    once op park(w: Waker, d: Int) -> Bool;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
effect Warm {
    once op nap(d: Int) -> Unit;
}
handler Solo[rx: Reactor](s: Slots[Unit, once]) for Warm shared strict cross {
    once nap(d: Int) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_timeout(d));
        ()
    }
    finally {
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
handler Pool[rx: Reactor, sy: Sys, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker, d: Int) cont k { slot_submit[rx](self.s, w, k, op_park_timeout(d)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
                sys_run[sy](op_timeout(2000000));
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
                    if slot_next(self.s) {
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
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc]() -> Int {
    with wm = Solo[rx](slots[al]()) {
        wm.nap(1000)
    };
    let got = atomic(0);
    with ex = Pool[rx, sy, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            let q = ex.park(ex.waker(), 20000000);
            let o = fetch_add(&got, if q { 1 } else { 2 }, SeqCst);
            ()
        });
        ()
    };
    atomic_load(&got, SeqCst)
}
