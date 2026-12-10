// corpus.md §5.R.1 A-exec-held-loop-later-read ✅ R-exec-held-loop-later-write's neighbour: the later iteration only reads `b.v`, beside a task that reads it too, and `main` writes it after `Pool`'s `with`

// Value 7, trace `task`.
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
    let b = B { v: 5 };
    let go = true;
    with ex = Pool[rx, th](slots[al]()) {
        loop {
            if go {
                ex.spawn(|| -> Unit { let w = b.v; event("task") });
                go = false
            } else {
                ex.readable(1);
                let u = b.v;
                break
            }
        };
        ()
    };
    b.v = 7;
    b.v
}
