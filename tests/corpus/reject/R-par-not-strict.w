// corpus.md §5.R.2 R-par-not-strict ❌ R-Par

// --- shared setup ---
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Exec shared cross {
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
// `Pool` without `strict`: a branch resumes continuations another worker captured, and only a `strict` handler's suspensions keep their state portable, so a task may hold an `Rc` across `park`. Unchecked, the migration monitor fires.
//~ ERROR R-Par @18
//~ UNCHECKED violation migration
fn main[rx: Reactor, th: Threads, al: Alloc, fr: Free]() -> Int {
    with ex = Pool[rx, th](slots[al]()) {
        ex.spawn(|| -> Unit { let c = rc[al](1); ex.readable(1) on_abort { destroy c }; let v = *c; destroy c; () });
        ex.spawn(|| -> Unit { () });
        ()
    };
    0
}
