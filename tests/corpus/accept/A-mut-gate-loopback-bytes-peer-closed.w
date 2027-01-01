// corpus.md §5.K.196 A-mut-gate-loopback-bytes-peer-closed ✅ A-io-loopback-bytes-at with the accepted side closed before the client sends: `slot_bytes_at` answers 0 for a `send` whose peer has closed (it fails `EPIPE` first), so the log reads listen 0, connect 1, accept 1, close 0, send 1 and two closes 0: 0110100, and the send answers -32
// (kills `src/interp/device.rs:214:29: replace match guard !cn.peer_closed with true in M<'a, 'p, 't>::loopback_bytes`, as of 84896eb4, under which the send's entry answered its 4 bytes and the log read 0110500)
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
//~ OUTCOME value 110100032
fn main[lb: Loopback, al: Alloc]() -> Int {
    let misses = atomic(0);
    let log = atomic(0);
    let res = atomic(0);
    let out = array_repeat(0u8, 4);
    with ex = Asking[lb](slots[al](), &misses, &log) {
        let v = match ex.listen(ex.waker(), b"\x04\x00\x1f\x48\x7f\x00\x00\x01", 4) {
            Ok(l) => {
                let rc = ex.connect(ex.waker(), b"\x04\x00\x1f\x48\x7f\x00\x00\x01") on_abort { ex.close(ex.waker(), l); () };
                match rc {
                    Ok(cl) => {
                        let ra = ex.accept(ex.waker(), &l) on_abort { ex.close(ex.waker(), cl); ex.close(ex.waker(), l); () };
                        match ra {
                            Ok(sv) => {
                                ex.close(ex.waker(), sv);
                                let s = ex.send(ex.waker(), &cl, array_view(&out)) on_abort { ex.close(ex.waker(), cl); ex.close(ex.waker(), l); () };
                                ex.close(ex.waker(), cl);
                                ex.close(ex.waker(), l);
                                code(s)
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
    atomic_load(&log, SeqCst) *% 1000 +% atomic_load(&misses, SeqCst) *% 100 -% atomic_load(&res, SeqCst)
}
