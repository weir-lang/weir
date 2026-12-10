// Sixteen tasks on two workers mixing table timers and sys_run sleeps: under --sequential-par the native order is the interpreter's default (decision 11797; review p13).
effect Tasks {
    tail op waker() -> Waker;
    tail op wake(w: Waker) -> Unit;
    once op park(w: Waker, d: Int) -> Bool;
    once op sleep(d: Int) -> Unit;
    tail op now() -> Int;
    tail op nap(d: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, sy: Sys, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail waker() { slot_new(self.s) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once park(w: Waker, d: Int) cont k { slot_submit[rx](self.s, w, k, op_park_timeout(d)) }
    once sleep(d: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_timeout(d)) }
    tail now() { sys_run[sy](op_now()) }
    tail nap(d: Int) { sys_run[sy](op_timeout(d)) }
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
    with ex = Pool[rx, sy, th](slots[al]()) {
        ex.spawn(|| -> Unit { ex.nap(166); let a = fetch_add(&seen, 1, SeqCst); ex.sleep(78); let b = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(203); let a = fetch_add(&seen, 1, SeqCst); ex.nap(25); let b = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(38); let a = fetch_add(&seen, 1, SeqCst); ex.sleep(275); let b = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(49); let a = fetch_add(&seen, 1, SeqCst); ex.nap(188); let b = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(299); let a = fetch_add(&seen, 1, SeqCst); ex.sleep(30); let b = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(260); let a = fetch_add(&seen, 1, SeqCst); ex.nap(110); let b = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(20); let a = fetch_add(&seen, 1, SeqCst); ex.sleep(45); let b = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(223); let a = fetch_add(&seen, 1, SeqCst); ex.nap(215); let b = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(36); let a = fetch_add(&seen, 1, SeqCst); ex.sleep(124); let b = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(47); let a = fetch_add(&seen, 1, SeqCst); ex.nap(283); let b = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(218); let a = fetch_add(&seen, 1, SeqCst); ex.sleep(31); let b = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(290); let a = fetch_add(&seen, 1, SeqCst); ex.nap(64); let b = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(115); let a = fetch_add(&seen, 1, SeqCst); ex.sleep(299); let b = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(32); let a = fetch_add(&seen, 1, SeqCst); ex.nap(296); let b = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(300); let a = fetch_add(&seen, 1, SeqCst); ex.sleep(204); let b = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(26); let a = fetch_add(&seen, 1, SeqCst); ex.nap(114); let b = fetch_add(&seen, 1, SeqCst); () });
        ()
    };
    atomic_load(&seen, SeqCst) +% sys_run[sy](op_now()) *% 1000
}
