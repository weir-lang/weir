// corpus.md §5.R.6 A-io-device-order-once-per-path ✅ §4 device and device-oldest: eight timeouts submitted in reverse deadline order explore 702 paths, under the corpus's 1024: the device chooses submission or deadline order once per path, not at each reap
// One worker; each task adds its id and then shifts the total, so the value names the completion order; the default path completes earliest deadline first.
//~ OUTCOME value 1862778676
// --- shared setup ---
effect Tasks {
    tail op waker() -> Waker;
    tail op wake(w: Waker) -> Unit;
    once op park(w: Waker, d: Int) -> Bool;
    once op sleep(d: Int) -> Unit;
    tail op now() -> Int;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, sy: Sys, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    tail waker() { slot_new(self.s) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once park(w: Waker, d: Int) cont k { slot_submit[rx](self.s, w, k, op_park_timeout(d)) }
    once sleep(d: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_timeout(d)) }
    tail now() { sys_run[sy](op_now()) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..1 {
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
// --- case ---
fn pow10(r: Int) -> Int { if r <= 0 { 1 } else { 10 *% pow10(r -% 1) } }
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc]() -> Int {
    let got = atomic(0);
    with ex = Pool[rx, sy, th](slots[al]()) {
        ex.spawn(|| -> Unit { ex.sleep(80); let o = fetch_add(&got, 1, SeqCst); let p = fetch_add(&got, fetch_add(&got, 0, SeqCst) *% 10, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(70); let o = fetch_add(&got, 2, SeqCst); let p = fetch_add(&got, fetch_add(&got, 0, SeqCst) *% 10, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(60); let o = fetch_add(&got, 3, SeqCst); let p = fetch_add(&got, fetch_add(&got, 0, SeqCst) *% 10, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(50); let o = fetch_add(&got, 4, SeqCst); let p = fetch_add(&got, fetch_add(&got, 0, SeqCst) *% 10, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(40); let o = fetch_add(&got, 5, SeqCst); let p = fetch_add(&got, fetch_add(&got, 0, SeqCst) *% 10, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(30); let o = fetch_add(&got, 6, SeqCst); let p = fetch_add(&got, fetch_add(&got, 0, SeqCst) *% 10, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(20); let o = fetch_add(&got, 7, SeqCst); let p = fetch_add(&got, fetch_add(&got, 0, SeqCst) *% 10, SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(10); let o = fetch_add(&got, 8, SeqCst); let p = fetch_add(&got, fetch_add(&got, 0, SeqCst) *% 10, SeqCst); () });
        ()
    };
    atomic_load(&got, SeqCst)
}
