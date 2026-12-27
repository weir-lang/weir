// Tasks that yield, sleep and nap on two workers: under --sequential-par a thread that was chosen
// for a continuation another took since does not go first, so the turn of the device after 61
// continuations in a row falls where the interpreter's default run has it (round r16610).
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
        slot_drop(self.s)
    }
}
fn pow10(r: Int) -> Int { if r <= 0 { 1 } else { 10 *% pow10(r -% 1) } }
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc]() -> Int {
    let seen = atomic(0);
    let mix = atomic(0);
    with ex = Pool[rx, sy, th](slots[al]()) {
        ex.spawn(|| -> Unit { () });
        ex.spawn(|| -> Unit { for i0 in 0..20 { ex.yld() }; let x1 = fetch_add(&seen, 1, SeqCst); let y1 = fetch_add(&mix, (x1 +% 7) *% (ex.now() +% 2), SeqCst); ex.sleep(2500000); () });
        ex.spawn(|| -> Unit { ex.sleep(900); let x1 = fetch_add(&seen, 1, SeqCst); let y1 = fetch_add(&mix, (x1 +% 7) *% (ex.now() +% 3), SeqCst); ex.sleep(1000000); ex.sleep(50); for i6 in 0..20 { ex.yld() }; () });
        ex.spawn(|| -> Unit { for i0 in 0..150 { ex.yld() }; () });
        ex.spawn(|| -> Unit { for i0 in 0..200 { if atomic_load(&seen, SeqCst) < 2 { ex.yld() } else { () } }; ex.sleep(1); for i4 in 0..62 { ex.yld() }; for i6 in 0..61 { ex.yld() }; ex.nap(1000000); () });
        ex.spawn(|| -> Unit { ex.sleep(1389602); for i2 in 0..20 { ex.yld() }; ex.sleep(1); () });
        ()
    };
    atomic_load(&seen, SeqCst) +% atomic_load(&mix, SeqCst) *% 1000003 +% sys_run[sy](op_now()) *% 1000
}
