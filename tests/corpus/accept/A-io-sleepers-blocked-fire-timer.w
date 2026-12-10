// corpus.md §5.R.6 A-io-sleepers-blocked-fire-timer ✅ R-Device clause 10, §4 device clock: when every thread sleeps under `sys_run` and a table timer due first is in flight, the device completes it and the sleepers then wake in deadline order, each fired timer readying no thread until one does
// Two workers: B naps 50 ns on a table timer (digit 2), A sleeps 100 ns (1) and C 200 ns (3) under `sys_run`; ranks are digits from the lowest, plus the clock times 10^4: B, A, C at clock 200.
//~ OUTCOME value 2000321
// --- shared setup ---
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
// --- case ---
fn pow10(r: Int) -> Int { if r <= 0 { 1 } else { 10 *% pow10(r -% 1) } }
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc]() -> Int {
    let seen = atomic(0);
    let rank = atomic(0);
    with ex = Pool[rx, sy, th](slots[al]()) {
        ex.spawn(|| -> Unit { ex.sleep(50); let r = fetch_add(&rank, 1, SeqCst); let a = fetch_add(&seen, 2 *% pow10(r), SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(100); let r = fetch_add(&rank, 1, SeqCst); let a = fetch_add(&seen, 1 *% pow10(r), SeqCst); () });
        ex.spawn(|| -> Unit { ex.nap(200); let r = fetch_add(&rank, 1, SeqCst); let a = fetch_add(&seen, 3 *% pow10(r), SeqCst); () });
        ()
    };
    atomic_load(&seen, SeqCst) +% sys_run[sy](op_now()) *% 10000
}
