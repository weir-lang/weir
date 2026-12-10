// corpus.md §5.R.1 R-exec-held-loop-repointed-borrow ❌ R-Loan, R-Spawn: each iteration hands `Pool` a task reading through `p = r`, and re-points `r` from `a` to `b`; the third iteration writes `b.v` beside the second's task
// Decision 3180 (mutation pass): what a carried run depends on grows with the loop's head (`r` reaching `a`, then `b`), so the loop iterates until the carried runs gain no origin either, and the write meets the run of an earlier iteration that reads `b`. Unchecked, `readable` lets `finally`'s workers run that task beside the write (data-race monitor).
//~ ERROR R-Spawn @55
//~ ERROR R-Loan @64
//~ UNCHECKED violation data-race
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
struct B: forget { v: Int }
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let a = B { v: 1 };
    let b = B { v: 5 };
    let r = &a;
    let n = 0;
    with ex = Pool[rx, th](slots[al]()) {
        loop {
            if n == 2 {
                ex.readable(1);
                b.v = 7;
                break
            } else { () };
            let p = r;
            ex.spawn(|| -> Unit { let w = p.v; event("task") });
            r = &b;
            n = n +% 1
        };
        ()
    };
    b.v
}
