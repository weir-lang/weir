// Decision 576: a thread whose first device use cannot attach a worker (its descriptor table is
// full) gets the attach's errno as that op's result, not a halt, and attaches at a later use once
// descriptors are free. `fill` takes every descriptor with `sys_run` opens of `f` beneath the
// working directory (a thread with no worker takes none, decision 394, and runs a file op as its
// blocking call); then, through a completion executor, a read from the last one fails `Err(24)`, a
// sleep waits (TIMEOUT runs without a worker) and a close closes it (CLOSE does too), so an open
// after the executor succeeds. The opens close on the way back, and a read then attaches a worker
// and succeeds. `main` returns 241000: errno 24, the reopen, then errno 0.
effect Dev {
    once op read_at(c: &Fd, b: &mut Slice u8, off: usize) -> Result<usize, Int>;
    once op sleep(ns: Int) -> Unit;
    linear op close(fd: Fd) -> Result<Unit, Int>;
}
handler Ex[rx: Reactor](s: Slots[Unit, once]) for Dev shared strict cross {
    once read_at(c: &Fd, b: &mut Slice u8, off: usize) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_read_at(c, b, off)); () }
    once sleep(ns: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(ns)); () }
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
// An access's errno, 0 for a success.
fn code(r: Result<usize, Int>) -> Int {
    match r { Ok(n) => 0, Err(e) => e }
}
// `f` beneath `d`, opened READ | WRITE | CREATE.
fn open_f[sy: Sys](d: &Fd, name: &Slice u8) -> Result<Fd, Int> {
    sys_run[sy](op_openat(d, name, 7, 0o644))
}
// With no descriptor free, through a fresh executor: a read's errno times 10, plus 1 when the
// descriptor the executor then closed can be opened again.
fn at_full[rx: Reactor, al: Alloc, sy: Sys](d: &Fd, name: &Slice u8, last: Fd) -> Int {
    let r = 0;
    with ex = Ex[rx](slots[al]()) {
        let b: Array[1] u8 = array_repeat(0u8, 1);
        r = code(ex.read_at(&last, array_view_mut(&mut b), 0usize) on_abort { ex.close(last); () });
        ex.sleep(1000000) on_abort { ex.close(last); () };
        ex.close(last); ()
    };
    let reopened = match open_f[sy](d, name) {
        Ok(fd) => { sys_run[sy](op_close(fd)); 1 },
        Err(e) => 0
    };
    r *% 10 +% reopened
}
// Opens `f` until the table is full, runs `at_full` on the last descriptor, and closes the others
// on the way back.
fn fill[rx: Reactor, al: Alloc, sy: Sys](d: &Fd, name: &Slice u8, prev: Fd) -> Int {
    match open_f[sy](d, name) {
        Ok(fd) => {
            let r = fill[rx, al, sy](d, name, fd);
            sys_run[sy](op_close(prev));
            r
        },
        Err(e) => {
            if e == 24 { at_full[rx, al, sy](d, name, prev) } else { sys_run[sy](op_close(prev)); 0 -% e }
        }
    }
}
fn main[rx: Reactor, al: Alloc, sy: Sys, p: Panic]() -> Int {
    let name: Array[1] u8 = array_repeat(0u8, 1);
    byte_set[p](array_view_mut(&mut name), 0, 102u8);
    match sys_run[sy](op_cwd()) {
        Ok(d) => {
            let first = match open_f[sy](&d, array_view(&name)) {
                Ok(fd) => fill[rx, al, sy](&d, array_view(&name), fd),
                Err(e) => 0 -% e
            };
            let last = 0;
            match open_f[sy](&d, array_view(&name)) {
                Ok(fd) => {
                    with ex = Ex[rx](slots[al]()) {
                        let b: Array[1] u8 = array_repeat(0u8, 1);
                        last = code(ex.read_at(&fd, array_view_mut(&mut b), 0usize) on_abort { ex.close(fd); () });
                        ex.close(fd); ()
                    }
                },
                Err(e) => { last = 0 -% e }
            };
            sys_run[sy](op_close(d));
            first *% 1000 +% last
        },
        Err(e) => 0 -% e
    }
}
