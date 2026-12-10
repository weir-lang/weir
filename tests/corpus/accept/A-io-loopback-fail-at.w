// corpus.md §5.R.6 A-io-loopback-fail-at ✅ On the root's `Loopback` the program fails an enabled entry: `slot_fail_at[lb](self.s, 0, 104)` completes the oldest with `Err(104)` when its op waits on a descriptor (`connect`), and as `slot_reap_at` otherwise (`op_timeout`, `listen`, `close` complete whole); one outcome, 1042, with no `device-fault` choice; an index at the count answers 0 and fails nothing

// --- shared setup ---
effect Net {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
    once op listen(w: Waker, port: u16, backlog: Int) -> Result<Fd, Int>;
    once op connect(w: Waker, port: u16) -> Result<Fd, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
}
handler Faulty[lb: Loopback](s: Slots[Unit, once], misses: &Atomic[Int]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[lb](self.s, w, k, op_timeout(ns)) }
    once listen(w: Waker, port: u16, backlog: Int) cont k { slot_submit[lb](self.s, w, k, op_listen(0x7f000001u32, port, backlog)) }
    once connect(w: Waker, port: u16) cont k { slot_submit[lb](self.s, w, k, op_connect(0x7f000001u32, port)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[lb](self.s, w, k, op_close(fd)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let n = slot_enabled[lb](self.s);
                let miss = slot_fail_at[lb](self.s, n, 104);
                let m = fetch_add(self.misses, miss, SeqCst);
                let hit = slot_fail_at[lb](self.s, 0, 104);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
// The nap and the listener complete whole; the connect fails with the program's errno, 104, so the body answers 104 * 10 + 2; `misses` stays 0.
//~ OUTCOMES value 1042
fn main[lb: Loopback, al: Alloc]() -> Int {
    let misses = atomic(0);
    let out = atomic(0);
    with ex = Faulty[lb](slots[al](), &misses) {
        ex.nap(ex.waker(), 5);
        let v = match ex.listen(ex.waker(), 18461, 4) {
            Ok(l) => {
                let r = ex.connect(ex.waker(), 18461) on_abort { ex.close(ex.waker(), l); () };
                ex.close(ex.waker(), l);
                match r {
                    Ok(c) => { ex.close(ex.waker(), c); 1 },
                    Err(e) => e *% 10 +% 2
                }
            },
            Err(e) => e
        };
        atomic_store(&out, v, SeqCst)
    };
    atomic_load(&out, SeqCst) +% atomic_load(&misses, SeqCst) *% 100000
}
