// Both branches see the one timer in flight; one completes it, and the other counts that there is nothing to complete.
effect Ex { once op nap(w: Waker, ns: Int) -> Unit; tail op waker() -> Waker; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler H[rx: Reactor, th: Threads](s: Slots[Unit, once], log: &Atomic[Int]) for Ex shared strict cross {
    once nap(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns)) }
    tail waker() { slot_new(self.s) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) }
                else if slot_inflight(self.s) > 0 { let m = fetch_add(self.log, 1 -% slot_reap[rx](self.s), SeqCst); () }
                else { break }
            };
        };
        slot_drop(self.s)
    }
}
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let log = atomic(0);
    with ex = H[rx, th](slots[al](), &log) { ex.spawn(|| -> Unit { ex.nap(ex.waker(), 1) }); () };
    atomic_load(&log, SeqCst)
}
