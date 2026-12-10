// corpus.md §5.R.1 A-exec-two-workers ✅ systems.md §8.4's program, adapted to Core W v1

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
// `main` spawns task `a` (`ex.readable(1)`, then `fetch_add(&hits, 1)`) and task `b`, which takes a waker, spawns a child that wakes it, parks, and counts. The `with` body only spawns; the tasks run in `finally` on two workers. Value 2 on all 356 explored paths (`EVERY value 2`); trace `b, a` on the default path. systems.md §8.4: two tasks run on two workers; `b` hands its waker to a child before it parks, `a` waits on the reactor. Whichever runs first, `hits` ends at 2.
//~ OUTCOME value 2
//~ EVERY value 2
//~ TRACE b, a
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let hits = atomic(0);
    with ex = Pool[rx, th](slots[al]()) {
        ex.spawn(|| -> Unit { ex.readable(1); let o = fetch_add(&hits, 1, SeqCst); event("a") });
        ex.spawn(|| -> Unit {
            let w = ex.waker();
            ex.spawn(|| -> Unit { ex.wake(w) });
            ex.park(w);
            let o = fetch_add(&hits, 1, SeqCst);
            event("b")
        });
        ()
    };
    atomic_load(&hits, SeqCst)
}
