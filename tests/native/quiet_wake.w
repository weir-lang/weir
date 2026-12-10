// Decision 11523: a table gone quiet while an op is in flight wakes the threads blocked in
// `slot_next`, whose answer is now "none", unless every op in flight is on a worker's ring. Each
// of `rounds()` rounds runs a fresh two-worker executor: branch 0 runs tasks and leaves on "none"
// without reaping, branch 1 runs tasks and reaps. The round's task, taken by branch 0 (the
// spawner, whose shard holds it), first sleeps in `sys_run` (on the simulator the sleep falls due
// only once branch 1 waits in `slot_next` for the task to end; on a real backend 1 ms lets it get
// there), then naps as a table entry: listed (`slot_submit[lb]`, on the simulated network) in
// `mode()` 0, on a worker's ring (`slot_submit[rx]`) in mode 1, listed too on the simulator.
// Branch 0 then finds the table quiet and leaves, and branch 1 must answer "none" and reap the
// listed nap; a ring nap is applied by its owner's pump with no reap (decision 1740), whose push
// wakes branch 1 with its continuation. Every interpreter path ends `value rounds()`.
effect Tasks {
    tail op waker() -> Waker;
    tail op pause(d: Int) -> Unit;
    once op nap(w: Waker, d: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[sy: Sys, rx: Reactor, lb: Loopback, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail waker() { slot_new(self.s) }
    tail pause(d: Int) {
        let _ = sys_run[sy](op_timeout(d));
        ()
    }
    once nap(w: Waker, d: Int) cont k {
        if mode() == 0 {
            slot_submit[lb](self.s, w, k, op_timeout(d))
        } else {
            slot_submit[rx](self.s, w, k, op_timeout(d))
        }
    }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
                loop {
                    if slot_next(self.s) {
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
fn mode() -> Int { 0 }
fn rounds() -> Int { 10 }
fn main[sy: Sys, rx: Reactor, lb: Loopback, th: Threads, al: Alloc]() -> Int {
    let n = 0;
    let done = 0;
    loop {
        if n == rounds() { break } else { () };
        let got = atomic(0);
        with ex = Pool[sy, rx, lb, th](slots[al]()) {
            ex.spawn(|| -> Unit {
                ex.pause(1000000);
                ex.nap(ex.waker(), 1000);
                let o = fetch_add(&got, 1, SeqCst);
                ()
            });
            ()
        };
        done = done +% atomic_load(&got, SeqCst);
        n = n +% 1
    };
    done
}
