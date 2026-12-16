// Decision 556: `write_at` on a connected socket whose peer has closed, on a real backend.
// Whatever error each write gets, the process ends with an outcome: SIGPIPE is ignored.
effect Sock {
    once op listen(port: u16, backlog: Int) -> Result<Fd, Int>;
    once op connect(port: u16) -> Result<Fd, Int>;
    once op accept(l: &Fd) -> Result<Fd, Int>;
    once op write_at(c: &Fd, b: &Slice u8, off: usize) -> Result<usize, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
}
handler Open[rx: Reactor](s: Slots[Unit, once]) for Sock shared strict cross {
    once listen(port: u16, backlog: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_listen(0x7f000001u32, port, backlog)); () }
    once connect(port: u16) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_connect(0x7f000001u32, port)); () }
    once accept(l: &Fd) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_accept(l)); () }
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
        match ex.listen(8083, 4) {
            Ok(l) => {
                let rc = ex.connect(8083) on_abort { ex.close(l); () };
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
