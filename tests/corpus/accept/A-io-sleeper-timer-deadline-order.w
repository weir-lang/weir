// corpus.md §5.R.6 A-io-sleeper-timer-deadline-order ✅ R-Sys clause 2, R-Device clause 10, §4 device clock: a thread sleeping in `sys_run` and a timer in flight fall due in one deadline order: with every thread blocked, the device completes a 50 ns timer before a 100 ns sleeper wakes, as a real backend's worker does with no reap, and its task's 20 ns sleep ends before the 100 ns one too
// Two workers: A sleeps 100 ns under `sys_run` (rank digit 1), B naps 50 ns on a table timer (2) then sleeps 20 ns under `sys_run` (3); ranks are digits from the lowest, plus the clock times 10^4. The default path gives 132 at clock 100, the real backends' order; a `device` choice that fires a sleep early reaches the others.
//~ OUTCOME value 1000132
//~ OUTCOMES value 1000132 | value 1200321 | value 1700321
// --- shared setup ---
effect Tasks {
    once op sleep(d: Int) -> Unit;
    tail op nap(d: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, sy: Sys, th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once sleep(d: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_timeout(d)) }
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
        ex.spawn(|| -> Unit { ex.nap(100); let r = fetch_add(&rank, 1, SeqCst); let a = fetch_add(&seen, 1 *% pow10(r), SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(50); let r = fetch_add(&rank, 1, SeqCst); let a = fetch_add(&seen, 2 *% pow10(r), SeqCst); ex.nap(20); let r2 = fetch_add(&rank, 1, SeqCst); let b = fetch_add(&seen, 3 *% pow10(r2), SeqCst); () });
        ()
    };
    atomic_load(&seen, SeqCst) +% sys_run[sy](op_now()) *% 10000
}
