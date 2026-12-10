// corpus.md §5.R.3 R-held-move-mut-borrow-read ❌ R-Spawn

// The task's `move(r)` moves `r = &mut x` into its frame and writes `x` through it, so the `with` body may not use `x`, even to read it, until the `with` ends: a value a `move(…)` list moves in is held as a copy capture is, and one the task may write through is written as a captured `&mut` is (R-Held clause 5, R-Spawn clause 19; decision 2721). Unchecked, the body's `readable` hands its own continuation to `Pool`'s table, so `finally`'s two workers run the task and the rest of the body at once, and the read races the write (data-race monitor). With an executor that runs its tasks only after the body (a `finally` loop and no `par`), every schedule runs the write after the read, and no execution races (decision 2722).
//~ ERROR R-Spawn @51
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
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let x = 0;
    with ex = Pool[rx, th](slots[al]()) {
        let r = &mut x;
        ex.spawn(move(r) || -> Unit { *r = 1; event("task") });
        ex.readable(1);
        let y = x;
        ()
    };
    x
}
