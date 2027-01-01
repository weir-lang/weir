// corpus.md §5.R.8 A-io-udp-submit ✅ `op_recv_from` in flight waits for a datagram, and one with an `until` for no longer (R-Device clause 10): of two tasks that send to one socket either's comes first, each whole and from its own sender (12, 21), and the third receive, until 1 ms, times out (300). One asked to cancel is cancelled (its guard adds 1000), and the datagram that comes after is the next receive's (4000)
// The default device completes the older send first, and `explore` meets the other. Where the device ends a wait before another's instant, as it may any two timers, nothing is lost either.
//~ OUTCOME value 5312
//~ OUTCOMES value 5312 | value 5321
effect Net {
    tail op waker() -> Waker;
    tail op cancel(w: Waker) -> Unit;
    tail op now() -> Int;
    once op send(s: &Fd, b: &Slice u8, to: &Slice u8) -> Result<usize, Int>;
    once op recv(w: Waker, s: &Fd, b: &mut Slice u8, from: &mut Slice u8, until: Int) -> Result<usize, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Evented[rx: Reactor, sy: Sys](s: Slots[Unit, once]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    tail cancel(w: Waker) { slot_cancel[rx](self.s, w) }
    tail now() { sys_run[sy](op_now()) }
    once send(s: &Fd, b: &Slice u8, to: &Slice u8) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_send_to(s, b, to, 9223372036854775807)) }
    once recv(w: Waker, s: &Fd, b: &mut Slice u8, from: &mut Slice u8, until: Int) cont k { slot_submit[rx](self.s, w, k, op_recv_from(s, b, from, until)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_inflight(self.s) > 0 {
                let n = slot_reap[rx](self.s);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn code(r: Result<usize, Int>) -> Int { match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e } }
fn at[sy: Sys](s: &Fd) -> Array[24] u8 {
    let b: Array[24] u8 = array_repeat(0u8, 24);
    match sys_run[sy](op_sockname(s, 0, array_view_mut(&mut b))) { Ok(n) => (), Err(e) => event("sockname") };
    b
}
fn add_to(got: &Atomic[Int], n: Int) -> Unit { let o = fetch_add(got, n, SeqCst); () }
fn two[rx: Reactor, sy: Sys, al: Alloc](a: &Fd, b: &Fd, c: &Fd, got: &Atomic[Int]) -> Unit {
    let none = 9223372036854775807;
    let to = at[sy](c);
    with ex = Evented[rx, sy](slots[al]()) {
        ex.spawn(|| -> Unit {
            let bytes: Array[4] u8 = array_repeat(0u8, 4);
            let from: Array[24] u8 = array_repeat(0u8, 24);
            for i in 0..2 {
                // As many bytes as the number of its sender.
                let n = code(ex.recv(ex.waker(), c, array_view_mut(&mut bytes), array_view_mut(&mut from), none));
                let by = at[sy](if n == 1 { a } else { b });
                if load_le<u64>(array_view(&from), 0) == load_le<u64>(array_view(&by), 0) { () } else { event("another sender") };
                add_to(got, if i == 0 { n *% 10 } else { n })
            };
            let t = ex.now() +% 1000000;
            let n = code(ex.recv(ex.waker(), c, array_view_mut(&mut bytes), array_view_mut(&mut from), t));
            if ex.now() >= t { () } else { event("early") };
            add_to(got, if n == 0 -% 110 { 300 } else { 0 })
        });
        ex.spawn(|| -> Unit { if code(ex.send(a, b"1", array_view(&to))) == 1 { () } else { event("send") } });
        ex.spawn(|| -> Unit { if code(ex.send(b, b"22", array_view(&to))) == 2 { () } else { event("send") } })
    }
}
fn cancelled[rx: Reactor, sy: Sys, al: Alloc](a: &Fd, c: &Fd, got: &Atomic[Int]) -> Unit {
    let none = 9223372036854775807;
    let to = at[sy](c);
    with ex = Evented[rx, sy](slots[al]()) {
        let w = ex.waker();
        ex.spawn(|| -> Unit {
            let bytes: Array[4] u8 = array_repeat(0u8, 4);
            let from: Array[24] u8 = array_repeat(0u8, 24);
            let n = code(ex.recv(w, c, array_view_mut(&mut bytes), array_view_mut(&mut from), none)) on_abort { add_to(got, 1000) };
            event("not cancelled")
        });
        ex.spawn(|| -> Unit { ex.cancel(w) })
    };
    let n = sys_run[sy](op_send_to(a, b"4444", array_view(&to), none));
    let bytes: Array[4] u8 = array_repeat(0u8, 4);
    let from: Array[24] u8 = array_repeat(0u8, 24);
    add_to(got, 1000 *% code(sys_run[sy](op_recv_from(c, array_view_mut(&mut bytes), array_view_mut(&mut from), none))))
}
fn main[rx: Reactor, sy: Sys, al: Alloc]() -> Int {
    let here = b"\x04\x00\x00\x00\x7f\x00\x00\x01";
    let got = atomic(0);
    match sys_run[sy](op_bind(here, 0)) {
        Ok(a) => {
            match sys_run[sy](op_bind(here, 0)) {
                Ok(b) => {
                    match sys_run[sy](op_bind(here, 0)) {
                        Ok(c) => {
                            two[rx, sy, al](&a, &b, &c, &got);
                            cancelled[rx, sy, al](&a, &c, &got);
                            sys_run[sy](op_close(c));
                            ()
                        },
                        Err(e) => event("bind")
                    };
                    sys_run[sy](op_close(b));
                    ()
                },
                Err(e) => event("bind")
            };
            sys_run[sy](op_close(a));
            ()
        },
        Err(e) => event("bind")
    };
    atomic_load(&got, SeqCst)
}
