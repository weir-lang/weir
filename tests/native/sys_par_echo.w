// Decision 389 B2 (c). R-Sys × R-Par: two `par` branches of one handler run device ops in `sys_run`. The server's `accept` and `recv` and the client's `recv` block until the other branch's op enables them (the rt.c condvar, the interpreter's `DeviceWait`); the client is spawned after `listen`, so its `connect` finds the listener on every path. Under `--sequential-par` the branches' serialised threads hand the run token over where one blocks (decision 2540), so the program is in the deterministic differential too.
// The address record (systems.md §27.2) of port `port` of `127.0.0.1`.
fn at(port: u16) -> Array[8] u8 {
    [4u8, 0u8, wrap<u16, u8>(port), wrap<u16, u8>(shr_proved(port, 8u16)), 127u8, 0u8, 0u8, 1u8]
}
effect Exec {
    once op listen(at: &Slice u8, backlog: Int) -> Result<Fd, Int>;
    once op connect(at: &Slice u8) -> Result<Fd, Int>;
    once op accept(l: &Fd) -> Result<Fd, Int>;
    linear op recv(fd: &Fd, b: &mut Slice u8) -> Result<usize, Int>;
    linear op send(fd: &Fd, b: &Slice u8) -> Result<usize, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Par[sy: Sys, th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail listen(at: &Slice u8, backlog: Int) { sys_run[sy](op_listen(at, backlog, 0)) }
    tail connect(at: &Slice u8) { sys_run[sy](op_connect(at, 9223372036854775807)) }
    tail accept(l: &Fd) { sys_run[sy](op_accept(l, 9223372036854775807)) }
    tail recv(fd: &Fd, b: &mut Slice u8) { sys_run[sy](op_recv(fd, b, 9223372036854775807)) }
    tail send(fd: &Fd, b: &Slice u8) { sys_run[sy](op_send(fd, b, 9223372036854775807)) }
    tail close(fd: Fd) { sys_run[sy](op_close(fd)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
fn main[sy: Sys, th: Threads, al: Alloc]() -> Int {
    let got = atomic(0);
    with ex = Par[sy, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            let a = at(8080u16);
            match ex.listen(array_view(&a), 4) {
                Ok(l) => {
                    ex.spawn(|| -> Unit {
                        let a = at(8080u16);
                        match ex.connect(array_view(&a)) {
                            Ok(cl) => {
                                let out = array_repeat(0u8, 1);
                                let _ = byte_put(array_view_mut(&mut out), 0, 7u8);
                                let echo = array_repeat(0u8, 1);
                                let _ = ex.send(&cl, array_view(&out));
                                let _ = ex.recv(&cl, array_view_mut(&mut echo));
                                ex.close(cl); ()
                            },
                            Err(_) => ()
                        }
                    });
                    match ex.accept(&l) {
                        Ok(sv) => {
                            let inb = array_repeat(0u8, 1);
                            let _ = ex.recv(&sv, array_view_mut(&mut inb));
                            match byte_get(array_view(&inb), 0) { Some(x) => { if x == 7u8 { let _ = fetch_add(&got, 7, SeqCst); () } else { () } }, None => () };
                            let _ = ex.send(&sv, array_view(&inb));
                            ex.close(sv); ()
                        },
                        Err(_) => ()
                    };
                    ex.close(l); ()
                },
                Err(_) => ()
            }
        });
        ()
    };
    atomic_load(&got, SeqCst)
}
