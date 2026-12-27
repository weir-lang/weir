// Two sleeps of one deadline, the later called while a timer in flight is due first: under
// --sequential-par the caller's own is then the last of the tie, as in the interpreter's default run
// (round r16610: it was the first).
effect Tasks {
    tail op waker() -> Waker;
    tail op wake(w: Waker) -> Unit;
    once op park(w: Waker, d: Int) -> Bool;
    once op sleep(d: Int) -> Unit;
    tail op now() -> Int;
    tail op nap(d: Int) -> Unit;
    once op yld() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, sy: Sys, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail waker() { slot_new(self.s) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once park(w: Waker, d: Int) cont k { slot_submit[rx](self.s, w, k, op_park_timeout(d)) }
    once sleep(d: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_timeout(d)) }
    tail now() { sys_run[sy](op_now()) }
    tail nap(d: Int) { sys_run[sy](op_timeout(d)) }
    once yld() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..3 {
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
        slot_drop(self.s)
    }
}
fn pow10(r: Int) -> Int { if r <= 0 { 1 } else { 10 *% pow10(r -% 1) } }
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc]() -> Int {
    let seen = atomic(0);
    let mix = atomic(0);
    with ex = Pool[rx, sy, th](slots[al]()) {
        ex.spawn(|| -> Unit { ex.nap(900); () });
        ex.spawn(|| -> Unit { ex.sleep(1); () });
        ex.spawn(|| -> Unit { ex.nap(2938755); () });
        ex.spawn(|| -> Unit { ex.nap(900); let x3 = fetch_add(&seen, 1, SeqCst); let y3 = fetch_add(&mix, (x3 +% 7) *% (ex.now() +% 6), SeqCst); () });
        ex.spawn(|| -> Unit { let x9 = fetch_add(&seen, 1, SeqCst); let y9 = fetch_add(&mix, (x9 +% 7) *% (ex.now() +% 12), SeqCst); () });
        ()
    };
    atomic_load(&seen, SeqCst) +% atomic_load(&mix, SeqCst) *% 1000003 +% sys_run[sy](op_now()) *% 1000
}
