// corpus.md §5.K.22 A-reap-sibling-emptied-table ✅ R-Device
// Two `par` workers reap one `Loopback` table: on some schedules a worker blocks in `slot_reap` while the other completes the last entry itself, and the reaper must wake to answer 0 (decision 3792; kills `runnable`'s `ReapWait` arm `||`→`&&`, under which 12 of 887 paths deadlock, decision 3798).
//~ OUTCOME value 1
//~ EVERY value 1
effect Dev {
    tail op waker() -> Waker;
    once op listen(w: Waker, port: u16, backlog: Int) -> Result<Fd, Int>;
    once op accept(w: Waker, l: &Fd) -> Result<Fd, Int>;
    once op connect(w: Waker, port: u16) -> Result<Fd, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Net[lb: Loopback, th: Threads](s: Slots[Unit, once]) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once listen(w: Waker, port: u16, backlog: Int) cont k { slot_submit[lb](self.s, w, k, op_listen(0x7f000001u32, port, backlog)) }
    once accept(w: Waker, l: &Fd) cont k { slot_submit[lb](self.s, w, k, op_accept(l)) }
    once connect(w: Waker, port: u16) cont k { slot_submit[lb](self.s, w, k, op_connect(0x7f000001u32, port)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[lb](self.s, w, k, op_close(fd)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else if slot_inflight(self.s) > 0 {
                    let n = slot_reap[lb](self.s);
                    ()
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
fn main[lb: Loopback, th: Threads, al: Alloc]() -> Int {
    with ex = Net[lb, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            match ex.listen(ex.waker(), 7, 1) {
                Ok(l) => {
                    ex.spawn(|| -> Unit {
                        match ex.connect(ex.waker(), 7) {
                            Ok(c) => discard c,
                            Err(e) => (),
                        }
                    });
                    let ra = ex.accept(ex.waker(), &l) on_abort { ex.close(ex.waker(), l); () };
                    match ra {
                        Ok(c) => {
                            discard c;
                            ex.close(ex.waker(), l);

                        },
                        Err(e) => { ex.close(ex.waker(), l); () },
                    }
                },
                Err(e) => (),
            }
        });
        ()
    };
    1
}
