// corpus.md §5.K.19 A-exec-never-woken-cancelled ✅ A task parks on a waker nobody wakes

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
// the workers stop and the cleanup loop takes it with `slot_take_parked` and cancels it. Outcome value 1, trace `before`. (executor mutation pass; kills `slot_op`'s `slot_take_parked` arm deleted) A task parks on a waker nobody wakes: the workers stop and the second `finally` loop takes it with `slot_take_parked` and cancels it, so `after` never runs.
//~ OUTCOME value 1
//~ EVERY value 1
//~ TRACE before
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let hits = atomic(0);
    with ex = Pool[rx, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            let w = ex.waker();
            let o = fetch_add(&hits, 1, SeqCst);
            event("before");
            ex.park(w);
            let p = fetch_add(&hits, 10, SeqCst);
            event("after")
        });
        ()
    };
    atomic_load(&hits, SeqCst)
}
