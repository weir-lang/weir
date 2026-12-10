// corpus.md §5.K.184 A-exec-task-from-task-outer-capture ✅ R-Escape: a task spawned from a task captures a local declared before the executor's `with`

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
// The outer task, through `ex`, spawns an inner one capturing `got`, bound before `ex`'s `with`: the inner task is held until that `with`'s `finally` (R-Held clause 5), which `got` outlives, so the capture is inside the capability as a borrow argument's is (R-Bound clause 21; decision 1848). The main code holds the inner task from the outer literal on.
//~ OUTCOME value 1
//~ TRACE outer, inner
//| ex.spawn(|| { ex.spawn(|| { let _ = got.fetch_add(1, SeqCst); event("inner") }); event("outer") })
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let got = atomic(0);
    with ex = Pool[rx, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            ex.spawn(|| -> Unit { let o = fetch_add(&got, 1, SeqCst); event("inner") });
            event("outer")
        });
        ()
    };
    atomic_load(&got, SeqCst)
}
