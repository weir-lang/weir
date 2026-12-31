// corpus.md §5.K.203 A-io-label-at-connect-refused ✅ R-Device clause 14: a loopback `connect` to an address no listener serves reaches nothing, which `slot_label_at[lb](self.s, i, true)` answers -1
// (kills `src/interp/device.rs:302:25: delete - in M<'a, 'p, 't>::loopback_label`; decision 6337) Nothing listens on the port: the `connect`'s peer label is -1, logged plus 2 (`value 1`), and it is refused, so nothing is closed; a label of 1 would end `value 3`.
//~ OUTCOME value 1
effect Net {
    tail op waker() -> Waker;
    once op connect(w: Waker, at: &Slice u8) -> Result<Fd, Int>;
    once op send(w: Waker, c: &Fd, b: &Slice u8) -> Result<usize, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
}
handler Peer[lb: Loopback](s: Slots[Unit, once], log: &Atomic[Int]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once connect(w: Waker, at: &Slice u8) cont k { slot_submit[lb](self.s, w, k, op_connect(at, 9223372036854775807)) }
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
fn main[lb: Loopback, al: Alloc]() -> Int {
    let log = atomic(0);
    with ex = Peer[lb](slots[al](), &log) {
        match ex.connect(ex.waker(), b"\x04\x00\x28\x48\x7f\x00\x00\x01") {
            Ok(c) => { ex.close(ex.waker(), c); () },
            Err(e) => ()
        }
    };
    atomic_load(&log, SeqCst)
}
