// Decision 555: eight `par` branches whose step frames each hold a 1 MiB byte buffer live
// across `slot_next`; the frames live off the stack, so the run ends `value 8` at -O0 and -O2.
effect Dev {
    tail op waker() -> Waker;
    linear op sleep(w: Waker, ns: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[rx: Reactor, th: Threads, p: Panic](s: Slots[Unit, once]) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    linear sleep(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..8 {
            let big = array_repeat(0u8, 1048576);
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
            let x = byte_at[p](array_view(&big), 1048575);
            ()
        };
        slot_drop(self.s)
    }
}
fn main[rx: Reactor, th: Threads, al: Alloc, p: Panic]() -> Int {
    let got = atomic(0);
    with ex = Exec[rx, th, p](slots[al]()) {
        let i = 0;
        loop {
            if i >= 8 { break } else { () };
            ex.spawn(|| -> Unit {
                ex.sleep(ex.waker(), 1000000);
                let o = fetch_add(&got, 1, SeqCst);
                ()
            });
            i = i +% 1
        };
        ()
    };
    atomic_load(&got, SeqCst)
}
