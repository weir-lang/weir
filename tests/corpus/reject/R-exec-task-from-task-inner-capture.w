// corpus.md §5.K.184 R-exec-task-from-task-inner-capture ❌ R-Escape: the boundary of A-exec-task-from-task-outer-capture, `got` declared in the outer task's body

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
// As A-exec-task-from-task-outer-capture, with `got` the outer task's own local: it ends when the outer body returns, before the `finally` that runs the inner task. Unchecked, the inner task uses `got` after its scope.
//~ ERROR R-Escape @57
//~ UNCHECKED violation cont-capture
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    with ex = Pool[rx, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            let got = atomic(0);
            ex.spawn(|| -> Unit { let o = fetch_add(&got, 1, SeqCst); event("inner") });
            event("outer")
        });
        ()
    };
    0
}
