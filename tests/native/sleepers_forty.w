// Forty tasks on two workers mixing table timers and sys_run sleeps: under --sequential-par the native order is the interpreter's default, and threaded runs end (decision 11797; review p18, a hang before).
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
        ex.spawn(|| -> Unit { ex.sleep(464); let x = fetch_add(&seen, 1, SeqCst); ex.nap(887); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(463); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(521); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(190); let x = fetch_add(&seen, 1, SeqCst); ex.nap(824); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(645); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(629); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(97); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(458); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(146); let x = fetch_add(&seen, 1, SeqCst); ex.nap(93); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(610); let x = fetch_add(&seen, 1, SeqCst); ex.nap(406); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(670); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(757); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(639); let x = fetch_add(&seen, 1, SeqCst); ex.nap(16); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(61); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(37); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(248); let x = fetch_add(&seen, 1, SeqCst); ex.nap(615); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(797); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(476); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(452); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(606); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(532); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(240); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(512); let x = fetch_add(&seen, 1, SeqCst); ex.nap(5); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(469); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(671); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(417); let x = fetch_add(&seen, 1, SeqCst); ex.nap(565); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(725); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(261); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(777); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(236); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(31); let x = fetch_add(&seen, 1, SeqCst); ex.nap(72); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(411); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(111); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(396); let x = fetch_add(&seen, 1, SeqCst); ex.nap(69); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(868); let x = fetch_add(&seen, 1, SeqCst); ex.nap(702); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(219); let x = fetch_add(&seen, 1, SeqCst); ex.nap(215); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(482); let x = fetch_add(&seen, 1, SeqCst); ex.nap(385); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(430); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(75); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(798); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(692); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(345); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(90); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(341); let x = fetch_add(&seen, 1, SeqCst); ex.nap(16); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(777); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(121); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(253); let x = fetch_add(&seen, 1, SeqCst); ex.nap(724); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(12); let x = fetch_add(&seen, 1, SeqCst); ex.nap(62); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(817); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(499); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(699); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(573); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(459); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(522); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(750); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(788); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(430); let x = fetch_add(&seen, 1, SeqCst); ex.nap(660); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(120); let x = fetch_add(&seen, 1, SeqCst); ex.nap(405); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(218); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(1); let y = fetch_add(&seen, 1, SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(886); let x = fetch_add(&seen, 1, SeqCst); ex.sleep(823); let y = fetch_add(&seen, 1, SeqCst); () });
        ()
    };
    atomic_load(&seen, SeqCst) +% sys_run[sy](op_now()) *% 1000
}
