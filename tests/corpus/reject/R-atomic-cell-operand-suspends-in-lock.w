// corpus.md §5.V R-atomic-cell-operand-suspends-in-lock ❌ R-Envelope: an atomic built-in's cell operand that suspends, inside a `with_lock` critical section (hole 3902)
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
fn pick[ex: Exec](c: &Atomic[Int]) -> &{c} Atomic[Int] { ex.readable(1); c }
// --- case ---
// `fetch_add(pick[ex](&a), 1, SeqCst)` in a `with_lock` callback: `pick` suspends on the reactor before handing back the cell, so the callback takes an S edge and R-LockEnvelope rejects it (R-Envelope), as it does `let r = pick[ex](&a); fetch_add(r, 1, SeqCst)`. The atomic built-ins dropped their cell operand's effects (hole 3902), so this form was accepted. Unchecked, as in R-lock-suspend: task 1 suspends holding `m`, and on the path where the other worker resumes it, that worker releases the lock task 1's first worker took (`lock-thread`).
//~ ERROR R-Envelope @52
//~ UNCHECKED violation lock-thread
fn main[rx: Reactor, th: Threads, l: Lock, al: Alloc]() -> Int {
    let m = mutex(0);
    let a = atomic(0);
    with ex = Pool[rx, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            l.with_lock(&m, |x: &mut Int| -> Unit { let o = fetch_add(pick[ex](&a), 1, SeqCst); *x = *x +% o })
        });
        ex.spawn(|| -> Unit {
            l.with_lock(&m, |x: &mut Int| -> Unit { *x = *x +% 2 })
        });
        ()
    };
    l.with_lock(&m, |x: &mut Int| -> Int { *x })
}
