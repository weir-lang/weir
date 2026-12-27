// The caller of a `par` waits for its branches while one sleeps and one reaps, on three workers: it
// looks at the clock as a thread of the `par` does, so the threaded simulator ends (before, it took
// the reaper for ready and woke no one; round r16610's review, a generated program).
// generated: seed 510, branches pbpa
effect Tasks {
    tail op waker() -> Waker;
    tail op wake(w: Waker) -> Unit;
    once op park(w: Waker, d: Int) -> Bool;
    once op sleep(d: Int) -> Unit;
    once op yld() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
    tail op nap(d: Int) -> Unit;
    tail op log(i: Int) -> Unit;
    tail op tick(i: Int) -> Unit;
}
handler Solo[rx: Reactor, sy: Sys, l: Lock](s: Slots[Unit, once], mx: &Mutex[Int], seen: &Atomic[Int]) for Tasks shared strict cross {
    tail waker() { slot_new(self.s) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once park(w: Waker, d: Int) cont k { slot_submit[rx](self.s, w, k, op_park_timeout(d)) }
    once sleep(d: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_timeout(d)) }
    once yld() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    tail nap(d: Int) { let r = sys_run[sy](op_timeout(d)); () }
    tail log(i: Int) { l.with_lock(self.mx, |p: &mut Int| -> Unit { *p = *p *% 31 +% i }) }
    tail tick(i: Int) { let t = sys_run[sy](op_now()); let z = fetch_add(self.seen, 1, SeqCst); l.with_lock(self.mx, |p: &mut Int| -> Unit { *p = *p *% 31 +% i *% 7 +% t }) }
    finally {
        loop {
                    if slot_next(self.s) {
                        let k = slot_take(self.s);
                        resume k(());
                        slot_done(self.s)
                    } else if slot_inflight(self.s) > 0 {
                        let n = slot_reap[rx](self.s);
                        ()
                    } else { break }
                };
        slot_drop(self.s)
    }
}
handler Pool[rx: Reactor, sy: Sys, th: Threads, l: Lock, al: Alloc](s: Slots[Unit, once], mx: &Mutex[Int], seen: &Atomic[Int]) for Tasks shared strict cross {
    tail waker() { slot_new(self.s) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once park(w: Waker, d: Int) cont k { slot_submit[rx](self.s, w, k, op_park_timeout(d)) }
    once sleep(d: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_timeout(d)) }
    once yld() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    tail nap(d: Int) { let r = sys_run[sy](op_timeout(d)); () }
    tail log(i: Int) { l.with_lock(self.mx, |p: &mut Int| -> Unit { *p = *p *% 31 +% i }) }
    tail tick(i: Int) { let t = sys_run[sy](op_now()); let z = fetch_add(self.seen, 1, SeqCst); l.with_lock(self.mx, |p: &mut Int| -> Unit { *p = *p *% 31 +% i *% 7 +% t }) }
    finally {
        par[th] i in 0..4 { if i == 0 { let z1 = sys_run[sy](op_timeout(50)); l.with_lock(self.mx, |p: &mut Int| -> Unit { *p = *p *% 31 +% 2 }); let z3 = fetch_add(self.seen, 1, SeqCst); () } else if i == 1 { with e1 = Solo[rx, sy, l](slots[al](), self.mx, self.seen) { e1.spawn(|| -> Unit { e1.tick(4); for i5 in 0..61 { e1.yld() }; e1.nap(999999); for i6 in 0..60 { e1.yld() }; () }); e1.spawn(|| -> Unit { for i7 in 0..100 { if atomic_load(self.seen, SeqCst) < 1 { e1.yld() } else { () } }; () }); () } } else if i == 2 { let z8 = fetch_add(self.seen, 1, SeqCst); let z9 = sys_run[sy](op_timeout(900)); () } else { loop {
                    if slot_next(self.s) {
                        let k = slot_take(self.s);
                        resume k(());
                        slot_done(self.s)
                    } else if slot_inflight(self.s) > 0 {
                        let n = slot_reap[rx](self.s);
                        ()
                    } else { break }
                } } };
        slot_drop(self.s)
    }
}
fn main[rx: Reactor, sy: Sys, th: Threads, l: Lock, al: Alloc]() -> Int {
    let seen = atomic(0);
    let mx = mutex(0);
    with ex = Pool[rx, sy, th, l, al](slots[al](), &mx, &seen) {
        ex.spawn(|| -> Unit { ex.log(10); ex.log(11); () });
        ex.spawn(|| -> Unit { ex.tick(12); ex.sleep(1500000); for i13 in 0..20 { ex.yld() }; ex.sleep(999999); () });
        ex.spawn(|| -> Unit { ex.log(14); let w15 = ex.waker(); ex.spawn(|| -> Unit { for i16 in 0..61 { ex.yld() }; ex.wake(w15); () }); let b15 = ex.park(w15, 1); if b15 { ex.log(17) } else { () }; () });
        ex.spawn(|| -> Unit { ex.tick(18); () });
        ex.spawn(|| -> Unit { ex.sleep(2500000); for i19 in 0..122 { ex.yld() }; let w20 = ex.waker(); ex.spawn(|| -> Unit { for i21 in 0..63 { ex.yld() }; ex.wake(w20); () }); let b20 = ex.park(w20, 3000000); if b20 { ex.log(22) } else { () }; for i23 in 0..62 { ex.yld() }; () });
        ()
    };
    let v = l.with_lock(&mx, |p: &mut Int| -> Int { *p });
    v *% 1000003 +% atomic_load(&seen, SeqCst) +% sys_run[sy](op_now()) *% 1000
}

