// corpus.md §5.R.6 R-io-loan-captured-write ❌ R-Spawn
// Task A lends `&mut cell.b`, bytes of a captured local, to an in-flight recv; the parent writes `cell` while the device may still write it. R-Spawn rejects the captured write (the checker, not the monitor, is the guard), and the parent's write of `cell` beside the held task (R-Spawn clause 14, decision 1822). `Cell` is not `copy`, so the task holds `cell` by reference: a byte array alone it would hold as a copy (R-Held clause 4, decision 4865).
// --- shared setup ---
effect Net {
    tail op waker() -> Waker;
    once op socket(w: Waker, at: &Slice u8, ty: Int) -> Result<Fd, Int>;
    once op accept(w: Waker, l: &Fd) -> Result<Fd, Int>;
    once op recv(w: Waker, c: &Fd, b: &mut Slice u8) -> Result<usize, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
    tail op stop(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once socket(w: Waker, at: &Slice u8, ty: Int) cont k { slot_submit[rx](self.s, w, k, op_listen(at, ty, 0)) }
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
//~ ERROR R-Spawn @56
//~ ERROR R-Spawn @76
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let cell = Cell { b: array_repeat(0u8, 4) };
    with ex = Pool[rx, th](slots[al]()) {
        let wr = ex.waker();
        ex.spawn(|| -> Unit {
            match ex.socket(ex.waker(), b"\x04\x00\x02\x00\x7f\x00\x00\x01", 1) {
                Ok(l) => {
                    let r2 = ex.accept(ex.waker(), &l) on_abort { ex.close(ex.waker(), l); () };
                    match r2 {
                        Ok(c) => {
                            let r3 = ex.recv(wr, &c, array_view_mut(&mut cell.b)) on_abort { ex.close(ex.waker(), c); ex.close(ex.waker(), l); () };
                            ex.close(ex.waker(), c);
                            ex.close(ex.waker(), l);
                            event("data")
                        },
                        Err(e) => {
                            ex.close(ex.waker(), l);
                            event("accept")
                        }
                    }
                },
                Err(e) => event("socket")
            }
        });
        cell = Cell { b: array_repeat(0u8, 4) };
        ()
    };
    0
}
struct Cell: forget { b: Array[4] u8 }
