// corpus.md §5.K.203 A-io-label-at-listener-off-loopback ✅ R-Device clause 14: a listener `sys_run` made, off the loopback network, carries label -1, which `slot_label_at[lb](self.s, i, true)` answers for a loopback `connect` that reaches it
// (kills `src/interp/device.rs:599:48: delete - in M<'a, 'p, 't>::device_io`; decision 6250) The listener is made by `sys_run`, so no `Loopback` completion labels it: the `connect` reaching it answers -1 for its peer, and the `close` after it -1 as every op but `recv`, `send`, `poll` and `connect` does; each is logged plus 2, one digit apiece, so a listener labelled 1 would end `value 31`.
//~ OUTCOME value 11
effect Net {
    tail op waker() -> Waker;
    once op connect(w: Waker, at: &Slice u8) -> Result<Fd, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
}
handler Peer[lb: Loopback](s: Slots[Unit, once], log: &Atomic[Int]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once connect(w: Waker, at: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_connect(at, 9223372036854775807)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[lb](self.s, w, k, op_close(fd)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let peer = slot_label_at[lb](self.s, 0, true);
                let l = atomic_load(self.log, SeqCst);
                atomic_store(self.log, l *% 10 +% peer +% 2, SeqCst);
                let hit = slot_reap_at[lb](self.s, 0);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn main[sy: Sys, lb: Loopback, al: Alloc]() -> Int {
    match sys_run[sy](op_listen(b"\x04\x00\x23\x48\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => {
            let log = atomic(0);
            with ex = Peer[lb](slots[al](), &log) {
                match ex.connect(ex.waker(), b"\x04\x00\x23\x48\x7f\x00\x00\x01") {
                    Ok(c) => { ex.close(ex.waker(), c); () },
                    Err(e) => ()
                }
            };
            sys_run[sy](op_close(l));
            atomic_load(&log, SeqCst)
        },
        Err(e) => 0 -% e
    }
}
