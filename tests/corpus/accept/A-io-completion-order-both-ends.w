// corpus.md §5.R.6 A-io-completion-order-both-ends ✅ §4 device and device-oldest: four timeouts of 40, 30, 20 and 10 ns in flight together complete earliest deadline first on the default path, and `weir explore` meets every order, submission order among them, though reaching it from the deadline order would take three reorders: the device's order is chosen once per path, free
// Each task records its id at completion position p with weight 10^p: deadline order reads 1234, submission order 4321.
//~ OUTCOME value 1234
//~ OUTCOMES value 1234 | value 1243 | value 1324 | value 1342 | value 1423 | value 1432 | value 2134 | value 2143 | value 2314 | value 2341 | value 2413 | value 2431 | value 3124 | value 3142 | value 3214 | value 3241 | value 3412 | value 3421 | value 4123 | value 4132 | value 4213 | value 4231 | value 4312 | value 4321
// --- shared setup ---
effect Dev {
    once op sleep(d: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor](s: Slots[Unit, once]) for Dev shared strict cross {
    once sleep(d: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_timeout(d)) }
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
// --- case ---
fn pow10(r: Int) -> Int { if r <= 0 { 1 } else { 10 *% pow10(r -% 1) } }
fn main[rx: Reactor, al: Alloc]() -> Int {
    let got = atomic(0);
    let rank = atomic(0);
    with ex = Pool[rx](slots[al]()) {
        ex.spawn(|| -> Unit { ex.sleep(40); let r = fetch_add(&rank, 1, SeqCst); let o = fetch_add(&got, 1 *% pow10(r), SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(30); let r = fetch_add(&rank, 1, SeqCst); let o = fetch_add(&got, 2 *% pow10(r), SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(20); let r = fetch_add(&rank, 1, SeqCst); let o = fetch_add(&got, 3 *% pow10(r), SeqCst); () });
        ex.spawn(|| -> Unit { ex.sleep(10); let r = fetch_add(&rank, 1, SeqCst); let o = fetch_add(&got, 4 *% pow10(r), SeqCst); () });
        ()
    };
    atomic_load(&got, SeqCst)
}
