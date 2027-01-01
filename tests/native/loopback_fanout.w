// Decision 390 (a): 100 concurrent real loopback clients, each a task of this program, served by a
// chain of acceptor tasks (each accepted connection spawns the next acceptor) on two `par` branches
// (two device workers). A client connects, sends one byte per request, receives each echo and
// closes; `main` returns how many echoes matched, which is 100 × `requests()` on every path. Run
// with `WEIR_DEVICE=uring` or `epoll` (the sockets are real). The test replaces the port 8081 and
// the body of `requests` (decision 393: allocation counts must not grow with requests).
// The address record (systems.md §27.2) of port `port` of `127.0.0.1`.
fn at(port: u16) -> Array[8] u8 {
    [4u8, 0u8, wrap<u16, u8>(port), wrap<u16, u8>(shr_proved(port, 8u16)), 127u8, 0u8, 0u8, 1u8]
}
fn requests() -> Int { 1 }
effect Sock {
    once op listen(at: &Slice u8, backlog: Int) -> Result<Fd, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
}
effect Net {
    once op connect(at: &Slice u8) -> Result<Fd, Int>;
    once op accept() -> Result<Fd, Int>;
    tail op take() -> Bool;
    tail op next_client() -> Bool;
    linear op recv(fd: &Fd, b: &mut Slice u8) -> Result<usize, Int>;
    linear op send(fd: &Fd, b: &Slice u8) -> Result<usize, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
    tail op matched() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Ls[sy: Sys] for Sock shared strict cross {
    tail listen(at: &Slice u8, backlog: Int) { sys_run[sy](op_listen(at, backlog, 0)) }
    tail close(fd: Fd) { sys_run[sy](op_close(fd)) }
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once], l: &Fd, n: Atomic[Int], c: Atomic[Int], max: Int, ok: &Atomic[Int]) for Net shared strict cross {
    once connect(at: &Slice u8) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_connect(at, 9223372036854775807));
        ()
    }
    once accept() cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_accept(self.l, 9223372036854775807));
        ()
    }
    tail take() { let i = fetch_add(&self.n, 1, SeqCst); i < self.max }
    tail next_client() { let i = fetch_add(&self.c, 1, SeqCst); i < self.max }
    linear recv(fd: &Fd, b: &mut Slice u8) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_recv(fd, b, 9223372036854775807));
        ()
    }
    linear send(fd: &Fd, b: &Slice u8) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_send(fd, b, 9223372036854775807));
        ()
    }
    linear close(fd: Fd) cont k {
        let w = slot_new(self.s);
        slot_submit[rx](self.s, w, k, op_close(fd));
        ()
    }
    tail matched() { let _ = fetch_add(self.ok, 1, SeqCst); () }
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
    let served = atomic(0);
    loop {
        let i = fetch_add(&served, 1, SeqCst);
        if i < requests() {
            let _ = ex.recv(&c, array_view_mut(&mut inb));
            let _ = ex.send(&c, array_view(&inb));
        } else {
            break
        }
    };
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
fn client[ex: Net portable migrates cross]() -> Unit {
    let a = at(8081u16);
    match ex.connect(array_view(&a)) {
        Ok(cl) => {
            let out = array_repeat(0u8, 1);
            let _ = byte_put(array_view_mut(&mut out), 0, 7u8);
            let echo = array_repeat(0u8, 1);
            let sent = atomic(0);
            loop {
                let i = fetch_add(&sent, 1, SeqCst);
                if i < requests() {
                    let _ = ex.send(&cl, array_view(&out));
                    let _ = ex.recv(&cl, array_view_mut(&mut echo));
                    match byte_get(array_view(&echo), 0) { Some(x) => { if x == 7u8 { ex.matched() } else { () } }, None => () };
                } else {
                    break
                }
            };
            ex.close(cl); ()
        },
        Err(_) => ()
    }
}
fn clients[ex: Net portable migrates cross]() -> Unit {
    if ex.next_client() {
        ex.spawn(|| -> Unit { clients[ex]() });
        client[ex]()
    } else {
        ()
    }
}
fn main[sy: Sys, rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let ok = atomic(0);
    let a = at(8081u16);
    let listened = with lo = Ls[sy]() { lo.listen(array_view(&a), 128) };
    match listened {
        Ok(l) => {
            with ex = Pool[rx, th](slots[al](), &l, atomic(0), atomic(0), 100, &ok) {
                ex.spawn(|| -> Unit { acceptor[ex]() });
                ex.spawn(|| -> Unit { clients[ex]() });
                ()
            };
            with lo2 = Ls[sy]() { lo2.close(l); () };
            atomic_load(&ok, SeqCst)
        },
        Err(_) => 0
    }
}
