// corpus.md §5.V R-lock-suspend ❌ R-Envelope
//--- shared setup ---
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
// `l.with_lock(&m, |x| { ex.readable(1); *x = *x + 1 })` (core.md §8.16, systems.md §5.7): a `with_lock` critical section may not suspend (R-LockEnvelope → R-Envelope). Unchecked with two workers, task 1 suspends on the reactor while holding `m`: on the default path task 2 waits for `m` on the other worker, ending `inconclusive deadlock`; on a path where the other worker resumes task 1, that worker releases the lock task 1's first worker took, which the `lock-thread` monitor catches (decision 3640).
//~ ERROR R-Envelope @50
//~ UNCHECKED violation lock-thread
fn main[rx: Reactor, th: Threads, l: Lock, al: Alloc]() -> Int {
    let m = mutex(0);
    with ex = Pool[rx, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            l.with_lock(&m, |x: &mut Int| -> Unit { ex.readable(1); *x = *x +% 1 })
        });
        ex.spawn(|| -> Unit {
            l.with_lock(&m, |x: &mut Int| -> Unit { *x = *x +% 2 })
        });
        ()
    };
    l.with_lock(&m, |x: &mut Int| -> Int { *x })
}
