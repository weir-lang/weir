// corpus.md §5.R.6 A-io-cancel-timeout ✅ A cancel request on an in-flight `op_timeout`, whose op answers `Unit`, always wins (R-Device clause 7): the task unwinds through its guard, and a task the same clause resumes or parks after it resumes with no completion of its own

// The guard wakes the other task, so its continuation is the next one the thread resumes after the cancelled one: it holds no completion and must not take the cancel for its own.
//~ OUTCOME value 110
//~ TRACE resumed, guard, parked
effect Nap {
    tail op waker() -> Waker;
    tail op wake(w: Waker) -> Unit;
    once op nap(w: Waker, ns: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Naps[rx: Reactor](s: Slots[Unit, once]) for Nap shared strict cross {
    tail waker() { slot_new(self.s) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once nap(w: Waker, ns: Int) cont k {
        if ns > 0 {
            slot_submit[rx](self.s, w, k, op_timeout(ns));
            slot_cancel[rx](self.s, w)
        } else if ns == 0 {
            slot_push_ready(self.s, k)
        } else {
            slot_park(self.s, w, k)
        }
    }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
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
fn main[rx: Reactor, al: Alloc]() -> Int {
    let got = atomic(0);
    with ex = Naps[rx](slots[al]()) {
        let parked = ex.waker();
        ex.spawn(|| -> Unit {
            ex.nap(ex.waker(), 3000000000) on_abort {
                event("guard");
                ex.wake(parked);
                let o = fetch_add(&got, 10, SeqCst);
                ()
            };
            event("slept");
            ex.wake(parked);
            let o = fetch_add(&got, 1, SeqCst);
            ()
        });
        ex.spawn(|| -> Unit {
            ex.nap(ex.waker(), 0);
            event("resumed");
            ex.nap(parked, 0 -% 1);
            event("parked");
            let o = fetch_add(&got, 100, SeqCst);
            ()
        });
        ()
    };
    atomic_load(&got, SeqCst)
}
