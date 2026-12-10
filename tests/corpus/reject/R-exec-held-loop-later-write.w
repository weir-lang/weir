// corpus.md §5.R.1 R-exec-held-loop-later-write ❌ R-Spawn

// A first iteration hands `Pool` a task that reads `b.v`; a later one writes `b.v` while the task may still run, since a `cross` task runs beside the code after its hand-over until its `with` ends, iterations of the loop it was handed over in included (R-Held clause 6, R-Spawn clause 14; decision 2723). Unchecked, the body's `readable` hands its own continuation to the table, so `finally`'s two workers run the task and the write at once (data-race monitor).
//~ ERROR R-Spawn @56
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
    let b = B { v: 5 };
    let go = true;
    with ex = Pool[rx, th](slots[al]()) {
        loop {
            if go {
                ex.spawn(|| -> Unit { let w = b.v; event("task") });
                go = false
            } else {
                ex.readable(1);
                b.v = 7;
                break
            }
        };
        ()
    };
    b.v
}
