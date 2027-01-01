// Decision 556: `write_at` on a connected socket whose peer has closed, on a real backend.
// Whatever error each write gets, the process ends with an outcome: SIGPIPE is ignored.
// The address record (systems.md §27.2) of port `port` of `127.0.0.1`.
fn at(port: u16) -> Array[8] u8 {
    [4u8, 0u8, wrap<u16, u8>(port), wrap<u16, u8>(shr_proved(port, 8u16)), 127u8, 0u8, 0u8, 1u8]
}
effect Sock {
    once op listen(at: &Slice u8, backlog: Int) -> Result<Fd, Int>;
    once op connect(at: &Slice u8) -> Result<Fd, Int>;
    once op accept(l: &Fd) -> Result<Fd, Int>;
    once op write_at(c: &Fd, b: &Slice u8, off: usize) -> Result<usize, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
}
handler Open[rx: Reactor](s: Slots[Unit, once]) for Sock shared strict cross {
    once listen(at: &Slice u8, backlog: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_listen(at, backlog, 0)); () }
    once connect(at: &Slice u8) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_connect(at, 9223372036854775807)); () }
    once accept(l: &Fd) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_accept(l, 9223372036854775807)); () }
    once write_at(c: &Fd, b: &Slice u8, off: usize) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_write_at(c, b, off)); () }
    linear close(fd: Fd) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_close(fd)); () }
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
fn code(r: Result<usize, Int>) -> Int {
    match r { Ok(n) => 1000, Err(e) => e }
}
fn main[rx: Reactor, al: Alloc]() -> Int {
    let b: Array[4] u8 = array_repeat(0u8, 4);
    let got = 0;
    with ex = Open[rx](slots[al]()) {
        let a = at(8083u16);
        match ex.listen(array_view(&a), 4) {
            Ok(l) => {
                let a = at(8083u16);
                let rc = ex.connect(array_view(&a)) on_abort { ex.close(l); () };
                match rc {
                    Ok(c) => {
                        let ra = ex.accept(&l) on_abort { ex.close(c); ex.close(l); () };
                        match ra {
                            Ok(s) => {
                                ex.close(s);
                                let r1 = ex.write_at(&c, array_view(&b), 0usize) on_abort { ex.close(c); ex.close(l); () };
                                let r2 = ex.write_at(&c, array_view(&b), 0usize) on_abort { ex.close(c); ex.close(l); () };
                                let r3 = ex.write_at(&c, array_view(&b), 0usize) on_abort { ex.close(c); ex.close(l); () };
                                got = code(r1) *% 100000000 +% code(r2) *% 10000 +% code(r3)
                            },
                            Err(e) => { got = 1 }
                        };
                        ex.close(c); ()
                    },
                    Err(e) => { got = 2 }
                };
                ex.close(l); ()
            },
            Err(e) => { got = 3 }
        }
    };
    got
}
