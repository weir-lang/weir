// The last running thread ends while a table timer due before every sleep is in flight: the device completes it at the branch's end (decision 11797; review p16, a segfault there before).
effect Tasks {
    once op sleep(d: Int) -> Unit;
    tail op nap(d: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool1[rx: Reactor, sy: Sys](s: Slots[Unit, once]) for Tasks shared strict cross {
    once sleep(d: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_timeout(d)) }
    tail nap(d: Int) { sys_run[sy](op_timeout(d)) }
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
effect Nop {
    tail op nop() -> Unit;
}
handler Pair[rx: Reactor, sy: Sys, th: Threads, al: Alloc](s: Slots[Unit, once], got: &Atomic[Int]) for Nop shared strict cross {
    tail nop() { () }
    finally {
        par[th] i in 0..2 {
            if i == 0 {
                with ex = Pool1[rx, sy](slots[al]()) {
                    ex.spawn(|| -> Unit { ex.sleep(50); let o = fetch_add(self.got, 1, SeqCst); () });
                    ex.spawn(|| -> Unit { ex.nap(1000); let o = fetch_add(self.got, 10, SeqCst); () });
                    ()
                };
                ()
            } else {
                let c = atomic(0);
                loop {
                    let x = fetch_add(&c, 1, SeqCst);
                    if x > 2000000 { break } else { () }
                };
                let o = fetch_add(self.got, 100, SeqCst);
                ()
            }
        };
        slot_drop(self.s)
    }
}
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc]() -> Int {
    let got = atomic(0);
    with p = Pair[rx, sy, th, al](slots[al](), &got) { p.nop() };
    atomic_load(&got, SeqCst) +% sys_run[sy](op_now()) *% 1000
}
