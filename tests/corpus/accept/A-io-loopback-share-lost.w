// corpus.md §5.R.6 A-io-loopback-share-lost ✅ Of the simulated sockets that share a port the one the fewest datagrams reached gets the next (R-Device clause 12), and a datagram that `slot_short_at` loses reached none: of 1, 2 and 3, 1 lost, the first socket has 2 and the second 3
//~ OUTCOMES value 23
effect Net {
    once op bind(at: &Slice u8) -> Result<Fd, Int>;
    once op send(s: &Fd, b: &Slice u8, to: &Slice u8) -> Result<usize, Int>;
    once op recv(s: &Fd, b: &mut Slice u8, from: &mut Slice u8) -> Result<usize, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
}
handler World[lb: Loopback](s: Slots[Unit, once], sent: &Atomic[Int]) for Net shared strict cross {
    once bind(at: &Slice u8) cont k { slot_submit[lb](self.s, slot_new(self.s), k, op_bind(at, 1)) }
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
                if slot_bytes_at[lb](self.s, 0) == 0 -% 2 {
                    // Any draw: 0 loses it.
                    if fetch_add(self.sent, 1, SeqCst) == 0 {
                        check(slot_short_at[lb](self.s, 0, 0), 1, "lost")
                    } else {
                        check(slot_reap_at[lb](self.s, 0), 1, "sent")
                    }
                } else {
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
fn digit[n: Net](b: &Fd) -> Int {
    let c: Array[1] u8 = array_repeat(0u8, 1);
    let from: Array[24] u8 = array_repeat(0u8, 24);
    check(count(n.recv(b, array_view_mut(&mut c), array_view_mut(&mut from))), 1, "a receive");
    wrap<u8, Int>(load_le<u8>(array_view(&c), 0)) -% 48
}
fn talk[n: Net](a: &Fd, b: &Fd, to: &Slice u8) -> Int {
    check(count(n.send(a, b"1", to)), 1, "lost");
    check(count(n.send(a, b"2", to)), 1, "to the first");
    check(count(n.send(a, b"3", to)), 1, "to the second");
    digit[n](a) *% 10 +% digit[n](b)
}
fn main[lb: Loopback, al: Alloc]() -> Int {
    let got = atomic(0);
    let sent = atomic(0);
    let to = b"\x04\x00\x90\x1f\x7f\x00\x00\x01";
    with n = World[lb](slots[al](), &sent) {
        match n.bind(to) {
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
    atomic_load(&got, SeqCst)
}
