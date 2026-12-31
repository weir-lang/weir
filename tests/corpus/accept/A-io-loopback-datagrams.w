// corpus.md §5.R.6 A-io-loopback-datagrams ✅ On the root's `Loopback` the program misplaces a datagram (R-Device clause 12): `slot_short_at[lb](self.s, i, r)` of an `op_send_to` loses it (`r mod 3` of 0), doubles it (1) or holds it back behind the next that comes (2). `slot_bytes_at` answers -2 for an `op_send_to`, -1 for an `op_recv_from`, and -3 for one that only what was held back answers
// Sent are 1 as ever, 2 lost, 3 held back, 4 twice, 5 and 6 held back with none after them: 1 4 4 3 5 6
// are received, and 2 of the receives are told by -3.
//~ OUTCOMES value 1443562
effect Net {
    once op bind(at: &Slice u8) -> Result<Fd, Int>;
    once op send(s: &Fd, b: &Slice u8, to: &Slice u8) -> Result<usize, Int>;
    once op recv(s: &Fd, b: &mut Slice u8, from: &mut Slice u8) -> Result<usize, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
}
handler World[lb: Loopback](s: Slots[Unit, once], sent: &Atomic[Int], late: &Atomic[Int]) for Net shared strict cross {
    once bind(at: &Slice u8) cont k { slot_submit[lb](self.s, slot_new(self.s), k, op_bind(at, 0)) }
    once send(s: &Fd, b: &Slice u8, to: &Slice u8) cont k { slot_submit[lb](self.s, slot_new(self.s), k, op_send_to(s, b, to, 9223372036854775807)) }
    once recv(s: &Fd, b: &mut Slice u8, from: &mut Slice u8) cont k { slot_submit[lb](self.s, slot_new(self.s), k, op_recv_from(s, b, from, 9223372036854775807)) }
    linear close(fd: Fd) cont k { slot_submit[lb](self.s, slot_new(self.s), k, op_close(fd)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let n = slot_bytes_at[lb](self.s, 0);
                if n == 0 -% 2 {
                    let i = fetch_add(self.sent, 1, SeqCst);
                    // The socket the datagram goes to is this executor's, or none is there.
                    let there = slot_label_at[lb](self.s, 0, true);
                    check(there, if i == 6 { 0 -% 1 } else { slot_label_at[lb](self.s, 0, false) }, "the label of where it goes");
                    if i == 0 {
                        check(slot_reap_at[lb](self.s, 0), 1, "sent")
                    } else {
                        // Any draw: 6 loses it, -2 doubles it, 5 holds it back.
                        check(slot_short_at[lb](self.s, 0, if i == 1 { 6 } else if i == 3 { 0 -% 2 } else { 5 }), 1, "misplaced")
                    }
                } else {
                    if n == 0 -% 3 { let o = fetch_add(self.late, 1, SeqCst); () }
                    else { check(n, 0 -% 1, "the bytes of a bind, a receive or a close") };
                    check(slot_reap_at[lb](self.s, 0), 1, "reaped")
                }
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn check(got: Int, want: Int, what: Str) -> Unit { if got == want { () } else { event(what) } }
fn count(r: Result<usize, Int>) -> Int { match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e } }
fn talk[n: Net](a: &Fd, b: &Fd, to: &Slice u8) -> Int {
    check(count(n.send(a, b"1", to)), 1, "as ever");
    check(count(n.send(a, b"2", to)), 1, "lost");
    check(count(n.send(a, b"3", to)), 1, "held back");
    check(count(n.send(a, b"4", to)), 1, "twice");
    check(count(n.send(a, b"5", to)), 1, "held back again");
    check(count(n.send(a, b"6", to)), 1, "and again");
    check(count(n.send(a, b"7", b"\x04\x00\x09\x00\x7f\x00\x00\x01")), 1, "to nobody");
    let got = 0;
    let c: Array[1] u8 = array_repeat(0u8, 1);
    let from: Array[24] u8 = array_repeat(0u8, 24);
    for i in 0..6 {
        check(count(n.recv(b, array_view_mut(&mut c), array_view_mut(&mut from))), 1, "a receive");
        got = got *% 10 +% wrap<u8, Int>(load_le<u8>(array_view(&c), 0)) -% 48
    };
    got
}
fn main[lb: Loopback, al: Alloc]() -> Int {
    let got = atomic(0);
    let sent = atomic(0);
    let late = atomic(0);
    let to = b"\x04\x00\x90\x1f\x7f\x00\x00\x01";
    with n = World[lb](slots[al](), &sent, &late) {
        match n.bind(b"\x04\x00\x91\x1f\x7f\x00\x00\x01") {
            Ok(a) => {
                let r = n.bind(to) on_abort { n.close(a); () };
                match r {
                    Ok(b) => {
                        let v = talk[n](&a, &b, to) on_abort { n.close(b); n.close(a); () };
                        atomic_store(&got, v, SeqCst);
                        n.close(b) on_abort { n.close(a); () };
                        ()
                    },
                    Err(e) => event("a second bind")
                };
                n.close(a);
                ()
            },
            Err(e) => event("bind")
        }
    };
    atomic_load(&got, SeqCst) *% 10 +% atomic_load(&late, SeqCst)
}
