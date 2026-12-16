effect Sock {
    once op listen(port: u16, backlog: Int) -> Result<Fd, Int>;
    once op connect(port: u16) -> Result<Fd, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
}
effect Net {
    once op accept() -> Result<Fd, Int>;
    tail op take() -> Bool;
    linear op recv(fd: &Fd, b: &mut Slice u8) -> Result<usize, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Open[rx: Reactor](s: Slots[Unit, once]) for Sock shared strict cross {
    once listen(port: u16, backlog: Int) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_listen(0x7f000001u32, port, backlog));
        ()
    }
    once connect(port: u16) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_connect(0x7f000001u32, port));
        ()
    }
    linear close(fd: Fd) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_close(fd));
        ()
    }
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
    let b = array_repeat(0u8, 64);
    match ex.recv(&c, array_view_mut(&mut b)) { Ok(_) => (), Err(_) => () };
    event("served");
    ex.close(c); ()
}
fn acceptor[ex: Net portable migrates cross]() -> Unit {
    if ex.take() {
        match ex.accept() {
            Ok(c) => {
                ex.spawn(|| -> Unit { acceptor[ex]() });
                serve[ex](c)
            },
            Err(_) => event("done")
        }
    } else {
        event("done")
    }
}
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    with ex0 = Open[rx](slots[al]()) {
        match ex0.listen(2, 2) {
            Ok(l) => {
                let r1 = ex0.connect(2) on_abort { ex0.close(l); () };
                match r1 { Ok(c1) => { ex0.close(c1); () }, Err(_) => event("connect") };
                let r2 = ex0.connect(2) on_abort { ex0.close(l); () };
                match r2 { Ok(c2) => { ex0.close(c2); () }, Err(_) => event("connect") };
                with ex = Pool[rx, th](slots[al](), &l, atomic(0), 2) {
                    ex.spawn(|| -> Unit { acceptor[ex]() })
                };
                ex0.close(l); ()
            },
            Err(_) => event("listen")
        }
    };
    0
}
