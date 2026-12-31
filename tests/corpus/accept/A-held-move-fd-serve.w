// corpus.md §5.R.3 A-held-move-fd-serve ✅ An accepted connection's `Fd` moves into its serving task, `move(c on_abort { ex.close(ex.waker(), c); () })`: the task owns and closes it, and a cancellation before it starts closes it in the guard (R-Held clauses 4, 9; decision 1040)

// The listener task accepts one connection and hands it to a fresh task by a move list; `serve` closes it.
//~ OUTCOMES value 0
// --- shared setup ---
effect Net {
    tail op waker() -> Waker;
    once op listen(w: Waker, at: &Slice u8, backlog: Int) -> Result<Fd, Int>;
    once op connect(w: Waker, at: &Slice u8) -> Result<Fd, Int>;
    once op accept(w: Waker, l: &Fd) -> Result<Fd, Int>;
    once op recv(w: Waker, c: &Fd, b: &mut Slice u8) -> Result<usize, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
    tail op stop(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once listen(w: Waker, at: &Slice u8, backlog: Int) cont k { slot_submit[rx](self.s, w, k, op_listen(at, backlog, 0)) }
    once connect(w: Waker, at: &Slice u8) cont k { slot_submit[rx](self.s, w, k, op_connect(at, 9223372036854775807)) }
    once accept(w: Waker, l: &Fd) cont k { slot_submit[rx](self.s, w, k, op_accept(l, 9223372036854775807)) }
    once recv(w: Waker, c: &Fd, b: &mut Slice u8) cont k { slot_submit[rx](self.s, w, k, op_recv(c, b, 9223372036854775807)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[rx](self.s, w, k, op_close(fd)) }
    tail stop(w: Waker) { slot_cancel[rx](self.s, w) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..1 {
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
            if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
fn serve[ex: Net](w: Waker, c: Fd) -> Unit {
    ex.close(w, c);
    event("served")
}

fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    with ex = Pool[rx, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            match ex.listen(ex.waker(), b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4) {
                Ok(l) => {
                    ex.spawn(|| -> Unit {
                        match ex.connect(ex.waker(), b"\x04\x00\x90\x1f\x7f\x00\x00\x01") {
                            Ok(cl) => { ex.close(ex.waker(), cl); () },
                            Err(e) => event("connect")
                        }
                    });
                    let r = ex.accept(ex.waker(), &l) on_abort { ex.close(ex.waker(), l); () };
                    match r {
                        Ok(c) => {
                            ex.spawn(move(c on_abort { ex.close(ex.waker(), c); () }) || -> Unit {
                                serve[ex](ex.waker(), c)
                            });
                            ex.close(ex.waker(), l); ()
                        },
                        Err(e) => {
                            ex.close(ex.waker(), l);
                            event("accept")
                        }
                    }
                },
                Err(e) => event("listen")
            }
        });
        ()
    };
    0
}
