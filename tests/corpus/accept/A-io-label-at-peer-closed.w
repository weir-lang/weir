// corpus.md §5.K.203 A-io-label-at-peer-closed ✅ R-Device clause 14: a connection's peer that closed is labelled -1, which `slot_label_at[lb](self.s, i, true)` answers for a loopback `send` on the half left open
// (kills `src/interp/device.rs:290:18: delete - in M<'a, 'p, 't>::loopback_label`; decision 6337) The listen, connect and accept run under `sys_run`, and the accepted half closes before the connecting half's loopback `send`: its peer is a closed descriptor, labelled -1, as is the `close` after it; each is logged plus 2, one digit apiece, so a closed peer labelled 1 would end `value 31`.
//~ OUTCOME value 11
effect Net {
    tail op waker() -> Waker;
    once op send(w: Waker, c: &Fd, b: &Slice u8) -> Result<usize, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
}
handler Peer[lb: Loopback](s: Slots[Unit, once], log: &Atomic[Int]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once send(w: Waker, c: &Fd, b: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_send(c, b, 9223372036854775807)) }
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
    match sys_run[sy](op_listen(b"\x04\x00\x25\x48\x7f\x00\x00\x01", 4, 0)) {
        Ok(l) => {
            let v = match sys_run[sy](op_connect(b"\x04\x00\x25\x48\x7f\x00\x00\x01", 9223372036854775807)) {
                Ok(c) => {
                    match sys_run[sy](op_accept(&l, 9223372036854775807)) {
                        Ok(sv) => { sys_run[sy](op_close(sv)); () },
                        Err(e) => ()
                    };
                    let log = atomic(0);
                    let out = array_repeat(0u8, 4);
                    with ex = Peer[lb](slots[al](), &log) {
                        let r = ex.send(ex.waker(), &c, array_view(&out)) on_abort { ex.close(ex.waker(), c); () };
                        ex.close(ex.waker(), c);
                        ()
                    };
                    atomic_load(&log, SeqCst)
                },
                Err(e) => 0 -% e
            };
            sys_run[sy](op_close(l));
            v
        },
        Err(e) => 0 -% e
    }
}
