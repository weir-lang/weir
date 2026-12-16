// Decision 390 (c): a server for an external client. It serves two connections, echoing one byte on
// each, then returns 0 (the test connects from Rust, checks the bytes, and waits for the exit). Run
// with `WEIR_DEVICE=uring` or `epoll`. The test replaces the port 8082.
effect Sock {
    once op listen(port: u16, backlog: Int) -> Result<Fd, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
}
effect Net {
    once op accept() -> Result<Fd, Int>;
    tail op take() -> Bool;
    linear op recv(fd: &Fd, b: &mut Slice u8) -> Result<usize, Int>;
    linear op send(fd: &Fd, b: &Slice u8) -> Result<usize, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Ls[sy: Sys] for Sock shared strict cross {
    tail listen(port: u16, backlog: Int) { sys_run[sy](op_listen(0x7f000001u32, port, backlog)) }
    tail close(fd: Fd) { sys_run[sy](op_close(fd)) }
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once], l: &Fd, n: Atomic[Int], max: Int) for Net shared strict cross {
    once accept() cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_accept(self.l));
        ()
    }
    tail take() { let i = fetch_add(&self.n, 1, SeqCst); i < self.max }
    linear recv(fd: &Fd, b: &mut Slice u8) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_recv(fd, b));
        ()
    }
    linear send(fd: &Fd, b: &Slice u8) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_send(fd, b));
        ()
    }
    linear close(fd: Fd) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_close(fd));
        ()
    }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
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
        loop {
            if slot_inflight(self.s) > 0 {
                slot_cancel_all[rx](self.s);
                let n = slot_reap[rx](self.s);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn serve[ex: Net portable migrates cross](c: Fd) -> Unit {
    let inb = array_repeat(0u8, 1);
    let _ = ex.recv(&c, array_view_mut(&mut inb));
    let _ = ex.send(&c, array_view(&inb));
    ex.close(c); ()
}
fn acceptor[ex: Net portable migrates cross]() -> Unit {
    if ex.take() {
        match ex.accept() {
            Ok(c) => {
                ex.spawn(|| -> Unit { acceptor[ex]() });
                serve[ex](c)
            },
            Err(_) => ()
        }
    } else {
        ()
    }
}
fn main[sy: Sys, rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let listened = with lo = Ls[sy]() { lo.listen(8082, 16) };
    match listened {
        Ok(l) => {
            with ex = Pool[rx, th](slots[al](), &l, atomic(0), 2) {
                ex.spawn(|| -> Unit { acceptor[ex]() });
                ()
            };
            with lo2 = Ls[sy]() { lo2.close(l); () };
            0
        },
        Err(_) => 1
    }
}
