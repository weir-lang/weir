// Datagrams against deadlines and each other, in flight on a real device: four tasks on three
// threads receive from one socket, each until some 20 µs from now, what a fifth sends it some 20 µs
// apart, each datagram a number. Each number is received once, by one of them, however many waits
// end first and however many find that another took what there was: `value 8002000`, the sum to 4000,
// and `late` in the trace where a wait ended.
effect Net {
    tail op now() -> Int;
    once op sleep(d: Int) -> Unit;
    once op send(s: &Fd, b: &Slice u8, to: &Slice u8) -> Result<usize, Int>;
    once op recv(s: &Fd, b: &mut Slice u8, from: &mut Slice u8, until: Int) -> Result<usize, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, sy: Sys, th: Threads](s: Slots[Unit, once]) for Net shared strict cross {
    tail now() { sys_run[sy](op_now()) }
    once sleep(d: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_timeout(d)) }
    once send(s: &Fd, b: &Slice u8, to: &Slice u8) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_send_to(s, b, to, 9223372036854775807)) }
    once recv(s: &Fd, b: &mut Slice u8, from: &mut Slice u8, until: Int) cont k { slot_submit[rx](self.s, slot_new(self.s), k, op_recv_from(s, b, from, until)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..3 {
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
            }
        };
        slot_drop(self.s)
    }
}
fn code(r: Result<usize, Int>) -> Int { match r { Ok(n) => wrap<usize, Int>(n), Err(e) => 0 -% e } }
fn receives[ex: Net portable migrates cross](c: &Fd, left: &Atomic[Int], sum: &Atomic[Int], late: &Atomic[Int]) -> Unit {
    let b: Array[8] u8 = array_repeat(0u8, 8);
    let from: Array[24] u8 = array_repeat(0u8, 24);
    let i = 0;
    loop {
        if atomic_load(left, SeqCst) == 0 { break } else { () };
        i = i +% 1;
        let until = ex.now() +% 8000 +% bit_and(i, 7) *% 4000;
        let n = code(ex.recv(c, array_view_mut(&mut b), array_view_mut(&mut from), until));
        if n == 8 {
            let o = fetch_add(sum, wrap<i64, Int>(load_le<i64>(array_view(&b), 0)), SeqCst);
            let o = fetch_add(left, 0 -% 1, SeqCst);
            ()
        } else if n == 0 -% 110 {
            let o = fetch_add(late, 1, SeqCst);
            ()
        } else {
            event("recv")
        }
    }
}
fn main[rx: Reactor, sy: Sys, th: Threads, al: Alloc]() -> Int {
    let here = b"\x04\x00\x00\x00\x7f\x00\x00\x01";
    let sum = atomic(0);
    let left = atomic(4000);
    let late = atomic(0);
    match sys_run[sy](op_bind(here, 0)) {
        Ok(a) => {
            match sys_run[sy](op_bind(here, 0)) {
                Ok(c) => {
                    let to: Array[24] u8 = array_repeat(0u8, 24);
                    match sys_run[sy](op_sockname(&c, 0, array_view_mut(&mut to))) { Ok(n) => (), Err(e) => event("sockname") };
                    with ex = Pool[rx, sy, th](slots[al]()) {
                        for i in 0..4 {
                            ex.spawn(|| -> Unit { receives[ex](&c, &left, &sum, &late) })
                        };
                        ex.spawn(|| -> Unit {
                            let b: Array[8] u8 = array_repeat(0u8, 8);
                            for i in 0..4000 {
                                store_le<i64>(array_view_mut(&mut b), 0, wrap<Int, i64>(i +% 1));
                                if bit_and(i, 3) == 0 { () } else { ex.sleep(20000) };
                                if code(ex.send(&a, array_view(&b), array_view(&to))) == 8 { () } else { event("send") }
                            }
                        })
                    };
                    sys_run[sy](op_close(c));
                    ()
                },
                Err(e) => event("bind")
            };
            sys_run[sy](op_close(a));
            ()
        },
        Err(e) => event("bind")
    };
    if atomic_load(&late, SeqCst) > 0 { event("late") } else { () };
    atomic_load(&sum, SeqCst)
}
