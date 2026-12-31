// corpus.md §5.R.6 A-io-loopback-short-at ✅ On the root's `Loopback` the program takes an enabled byte op short: `slot_short_at[lb](self.s, 0, 4)` moves `1 + 4 mod (m - 1)` of the `m > 1` bytes the oldest entry could move, all of `m <= 1`, and completes any other op whole; a 4-byte send moves 2, a recv of those 2 moves 1, the next recv the last 1: one outcome, 211, with no `device-short` choice; an index at the count answers 0

// --- shared setup ---
effect Net {
    tail op waker() -> Waker;
    once op listen(w: Waker, at: &Slice u8, backlog: Int) -> Result<Fd, Int>;
    once op connect(w: Waker, at: &Slice u8) -> Result<Fd, Int>;
    once op accept(w: Waker, l: &Fd) -> Result<Fd, Int>;
    once op send(w: Waker, c: &Fd, b: &Slice u8) -> Result<usize, Int>;
    once op recv(w: Waker, c: &Fd, b: &mut Slice u8) -> Result<usize, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
}
handler Shorting[lb: Loopback](s: Slots[Unit, once], misses: &Atomic[Int]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once listen(w: Waker, at: &Slice u8, backlog: Int) cont k { slot_submit[lb](self.s, w, k, op_listen(at, backlog, 0)) }
    once connect(w: Waker, at: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_connect(at, 9223372036854775807)) }
    once accept(w: Waker, l: &Fd) cont k { slot_submit[lb](self.s, w, k, op_accept(l, 9223372036854775807)) }
    once send(w: Waker, c: &Fd, b: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_send(c, b, 9223372036854775807)) }
    once recv(w: Waker, c: &Fd, b: &mut Slice u8) cont k { slot_submit[lb](self.s, w, k, op_recv(c, b, 9223372036854775807)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[lb](self.s, w, k, op_close(fd)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let n = slot_enabled[lb](self.s);
                let miss = slot_short_at[lb](self.s, n, 4);
                let m = fetch_add(self.misses, miss, SeqCst);
                let hit = slot_short_at[lb](self.s, 0, 4);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn code(r: Result<usize, Int>) -> Int {
    match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e }
}
// --- case ---
// The send moves 1 + 4 mod 3 = 2 bytes, the first recv 1 + 4 mod 1 = 1 of them, the second the last one; `misses` stays 0.
//~ OUTCOMES value 211
fn main[lb: Loopback, al: Alloc]() -> Int {
    let misses = atomic(0);
    let res = atomic(0);
    let out = array_repeat(0u8, 4);
    let in1 = array_repeat(0u8, 4);
    let in2 = array_repeat(0u8, 4);
    with ex = Shorting[lb](slots[al](), &misses) {
        let v = match ex.listen(ex.waker(), b"\x04\x00\x1e\x48\x7f\x00\x00\x01", 4) {
            Ok(l) => {
                let rc = ex.connect(ex.waker(), b"\x04\x00\x1e\x48\x7f\x00\x00\x01") on_abort { ex.close(ex.waker(), l); () };
                match rc {
                    Ok(cl) => {
                        let ra = ex.accept(ex.waker(), &l) on_abort { ex.close(ex.waker(), cl); ex.close(ex.waker(), l); () };
                        match ra {
                            Ok(sv) => {
                                let s = ex.send(ex.waker(), &cl, array_view(&out)) on_abort { ex.close(ex.waker(), sv); ex.close(ex.waker(), cl); ex.close(ex.waker(), l); () };
                                let r1 = ex.recv(ex.waker(), &sv, array_view_mut(&mut in1)) on_abort { ex.close(ex.waker(), sv); ex.close(ex.waker(), cl); ex.close(ex.waker(), l); () };
                                let r2 = ex.recv(ex.waker(), &sv, array_view_mut(&mut in2)) on_abort { ex.close(ex.waker(), sv); ex.close(ex.waker(), cl); ex.close(ex.waker(), l); () };
                                ex.close(ex.waker(), sv);
                                ex.close(ex.waker(), cl);
                                ex.close(ex.waker(), l);
                                code(s) *% 100 +% code(r1) *% 10 +% code(r2)
                            },
                            Err(e) => { ex.close(ex.waker(), cl); ex.close(ex.waker(), l); e }
                        }
                    },
                    Err(e) => { ex.close(ex.waker(), l); e }
                }
            },
            Err(e) => e
        };
        atomic_store(&res, v, SeqCst)
    };
    atomic_load(&res, SeqCst) +% atomic_load(&misses, SeqCst) *% 100000
}
