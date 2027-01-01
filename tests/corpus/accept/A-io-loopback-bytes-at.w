// corpus.md §5.R.6 A-io-loopback-bytes-at ✅ On the root's `Loopback` the program asks how an enabled entry may misbehave before it completes it: `slot_bytes_at[lb](self.s, i)` answers -1 for an op that waits on no descriptor (`listen`, `close`: no fault applies), 0 for one that moves no bytes (`connect`, `accept`), and the bytes a `send` or `recv` would move whole; an index at the count answers -1. The oldest entry's answer, plus one, is logged digit by digit before `slot_reap_at[lb](self.s, 0)` completes it: 01155000, one outcome
// Decision 4007: `std::sim::NetWorld` draws a failure only where `slot_bytes_at` is at least 0 and a short count only where it is above 1, so no path completes an op that cannot fail as if it had failed.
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
handler Asking[lb: Loopback](s: Slots[Unit, once], misses: &Atomic[Int], log: &Atomic[Int]) for Net shared strict cross {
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
                let miss = slot_bytes_at[lb](self.s, n);
                if miss < 0 { () } else { let m = fetch_add(self.misses, 1, SeqCst); () };
                let b = slot_bytes_at[lb](self.s, 0);
                let l = atomic_load(self.log, SeqCst);
                atomic_store(self.log, l *% 10 +% b +% 1, SeqCst);
                let hit = slot_reap_at[lb](self.s, 0);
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
// listen -1, connect 0, accept 0, the 4-byte send 4, the recv of them 4, three closes -1: each plus one, in completion order.
//~ OUTCOMES value 1155000
fn main[lb: Loopback, al: Alloc]() -> Int {
    let misses = atomic(0);
    let log = atomic(0);
    let res = atomic(0);
    let out = array_repeat(0u8, 4);
    let in1 = array_repeat(0u8, 4);
    with ex = Asking[lb](slots[al](), &misses, &log) {
        let v = match ex.listen(ex.waker(), b"\x04\x00\x1f\x48\x7f\x00\x00\x01", 4) {
            Ok(l) => {
                let rc = ex.connect(ex.waker(), b"\x04\x00\x1f\x48\x7f\x00\x00\x01") on_abort { ex.close(ex.waker(), l); () };
                match rc {
                    Ok(cl) => {
                        let ra = ex.accept(ex.waker(), &l) on_abort { ex.close(ex.waker(), cl); ex.close(ex.waker(), l); () };
                        match ra {
                            Ok(sv) => {
                                let s = ex.send(ex.waker(), &cl, array_view(&out)) on_abort { ex.close(ex.waker(), sv); ex.close(ex.waker(), cl); ex.close(ex.waker(), l); () };
                                let r1 = ex.recv(ex.waker(), &sv, array_view_mut(&mut in1)) on_abort { ex.close(ex.waker(), sv); ex.close(ex.waker(), cl); ex.close(ex.waker(), l); () };
                                ex.close(ex.waker(), sv);
                                ex.close(ex.waker(), cl);
                                ex.close(ex.waker(), l);
                                code(s) *% 10 +% code(r1)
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
    atomic_load(&log, SeqCst) +% atomic_load(&misses, SeqCst) *% 100000000
}
