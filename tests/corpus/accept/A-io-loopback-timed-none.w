// corpus.md §5.R.6 A-io-loopback-timed-none ✅ On the root's `Loopback` a table whose ops in flight have no deadline has no timed wait: `slot_timed[lb](self.s)` answers 0, `slot_until_at[lb](self.s, 0)` the `Int` maximum, which is no deadline, and `slot_end_at[lb](self.s, 0, 110)` 0, ending nothing, so the listen in flight completes as ever (R-Device clause 11)
//~ OUTCOME value 1
effect Net {
    once op listen(at: &Slice u8) -> Result<Fd, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
}
handler Asked[lb: Loopback](s: Slots[Unit, once], right: &Atomic[Int]) for Net shared strict cross {
    once listen(at: &Slice u8) cont k { let w = slot_new(self.s); slot_submit[lb](self.s, w, k, op_listen(at, 4, 0)); () }
    linear close(fd: Fd) cont k { let w = slot_new(self.s); slot_submit[lb](self.s, w, k, op_close(fd)); () }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let n = slot_timed[lb](self.s) +% slot_end_at[lb](self.s, 0, 110);
                if both(n == 0, slot_until_at[lb](self.s, 0) == 9223372036854775807) { atomic_store(self.right, 1, SeqCst) } else { () };
                let hit = slot_reap_at[lb](self.s, 0);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn both(a: Bool, b: Bool) -> Bool { if a { b } else { false } }
fn main[lb: Loopback, al: Alloc]() -> Int {
    let right = atomic(0);
    let ok = atomic(0);
    with n = Asked[lb](slots[al](), &right) {
        match n.listen(b"\x04\x00\x90\x1f\x7f\x00\x00\x01") {
            Ok(l) => { n.close(l); atomic_store(&ok, 1, SeqCst) },
            Err(e) => ()
        }
    };
    atomic_load(&right, SeqCst) *% atomic_load(&ok, SeqCst)
}
