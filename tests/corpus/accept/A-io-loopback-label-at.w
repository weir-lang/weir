// corpus.md §5.R.6 A-io-loopback-label-at ✅ On the root's `Loopback` the program asks which process an enabled entry belongs to and which it reaches before it completes it: `slot_label_at[lb](self.s, i, false)` answers the label the entry carries (its submitter's, set by `slot_label`), and `slot_label_at[lb](self.s, i, true)` the label of the socket its op reaches: the listener a `connect` names, a connection's peer for a `send` or `recv` (an accepted half carries its `accept`'s label, one not yet accepted its listener's, a connected one its `connect`'s), -1 for `listen`, `accept` and `close`; an index at the count answers -1 both ways. Each entry's own label and its peer's plus one are logged as two digits before `slot_reap_at[lb](self.s, 0)` completes it: 102222302433404040, one outcome
// --- shared setup ---
effect Net {
    tail op waker() -> Waker;
    tail op relabel(l: Int) -> Int;
    once op listen(w: Waker, at: &Slice u8, backlog: Int) -> Result<Fd, Int>;
    once op connect(w: Waker, at: &Slice u8) -> Result<Fd, Int>;
    once op accept(w: Waker, l: &Fd) -> Result<Fd, Int>;
    once op send(w: Waker, c: &Fd, b: &Slice u8) -> Result<usize, Int>;
    once op recv(w: Waker, c: &Fd, b: &mut Slice u8) -> Result<usize, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
}
handler Labelled[lb: Loopback](s: Slots[Unit, once], misses: &Atomic[Int], log: &Atomic[Int]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    tail relabel(l: Int) { slot_label(self.s, l) }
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
                let own_miss = slot_label_at[lb](self.s, n, false);
                let peer_miss = slot_label_at[lb](self.s, n, true);
                if own_miss +% peer_miss +% 2 == 0 { () } else { let m = fetch_add(self.misses, 1, SeqCst); () };
                let own = slot_label_at[lb](self.s, 0, false);
                let peer = slot_label_at[lb](self.s, 0, true);
                let l = atomic_load(self.log, SeqCst);
                atomic_store(self.log, l *% 100 +% own *% 10 +% peer +% 1, SeqCst);
                let hit = slot_reap_at[lb](self.s, 0);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
// Process 1 listens; 2 connects (reaching the listener, 1) and sends to the half not yet accepted (the listener's, 1); 3 accepts; 2 sends to 3's half, 3 receives from 2's; 4 closes all three.
//~ OUTCOMES value 102222302433404040
fn main[lb: Loopback, al: Alloc]() -> Int {
    let misses = atomic(0);
    let log = atomic(0);
    let out = array_repeat(0u8, 4);
    let in1 = array_repeat(0u8, 4);
    with ex = Labelled[lb](slots[al](), &misses, &log) {
        let p = ex.relabel(1);
        let v = match ex.listen(ex.waker(), b"\x04\x00\x1f\x48\x7f\x00\x00\x01", 4) {
            Ok(l) => {
                let p = ex.relabel(2);
                let rc = ex.connect(ex.waker(), b"\x04\x00\x1f\x48\x7f\x00\x00\x01") on_abort { ex.close(ex.waker(), l); () };
                match rc {
                    Ok(cl) => {
                        let s0 = ex.send(ex.waker(), &cl, array_view(&out)) on_abort { ex.close(ex.waker(), cl); ex.close(ex.waker(), l); () };
                        let p = ex.relabel(3);
                        let ra = ex.accept(ex.waker(), &l) on_abort { ex.close(ex.waker(), cl); ex.close(ex.waker(), l); () };
                        match ra {
                            Ok(sv) => {
                                let p = ex.relabel(2);
                                let s = ex.send(ex.waker(), &cl, array_view(&out)) on_abort { ex.close(ex.waker(), sv); ex.close(ex.waker(), cl); ex.close(ex.waker(), l); () };
                                let p = ex.relabel(3);
                                let r1 = ex.recv(ex.waker(), &sv, array_view_mut(&mut in1)) on_abort { ex.close(ex.waker(), sv); ex.close(ex.waker(), cl); ex.close(ex.waker(), l); () };
                                let p = ex.relabel(4);
                                ex.close(ex.waker(), sv);
                                ex.close(ex.waker(), cl);
                                ex.close(ex.waker(), l);
                                0
                            },
                            Err(e) => { ex.close(ex.waker(), cl); ex.close(ex.waker(), l); e }
                        }
                    },
                    Err(e) => { ex.close(ex.waker(), l); e }
                }
            },
            Err(e) => e
        };
        ()
    };
    let m = atomic_load(&misses, SeqCst);
    if m == 0 { atomic_load(&log, SeqCst) } else { 0 -% m }
}
