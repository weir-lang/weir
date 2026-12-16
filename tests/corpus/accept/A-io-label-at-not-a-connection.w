// corpus.md §5.K.203 A-io-label-at-not-a-connection ✅ R-Device clause 14: a loopback `send` on a descriptor that is not a connection reaches no peer, which `slot_label_at[lb](self.s, i, true)` answers -1
// (kills `src/interp/device.rs:296:29: delete - in M<'a, 'p, 't>::loopback_label`; decision 6337) The `send` is on a listener `sys_run` made: no connection, so no peer, -1; the `close` after it -1 as every op but `recv`, `send`, `poll` and `connect` does; each is logged plus 2, one digit apiece, so a peer labelled 1 would end `value 31`.
//~ OUTCOME value 11
effect Net {
    tail op waker() -> Waker;
    once op connect(w: Waker, port: u16) -> Result<Fd, Int>;
    once op send(w: Waker, c: &Fd, b: &Slice u8) -> Result<usize, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
}
handler Peer[lb: Loopback](s: Slots[Unit, once], log: &Atomic[Int]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once connect(w: Waker, port: u16) cont k { slot_submit[lb](self.s, w, k, op_connect(0x7f000001u32, port)) }
    once send(w: Waker, c: &Fd, b: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_send(c, b)) }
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
    match sys_run[sy](op_listen(0x7f000001u32, 18471u16, 4)) {
        Ok(l) => {
            let log = atomic(0);
            let out = array_repeat(0u8, 4);
            with ex = Peer[lb](slots[al](), &log) {
                let r = ex.send(ex.waker(), &l, array_view(&out)) on_abort { ex.close(ex.waker(), l); () };
                ex.close(ex.waker(), l);
                ()
            };
            atomic_load(&log, SeqCst)
        },
        Err(e) => 0 -% e
    }
}
