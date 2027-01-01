// corpus.md §5.R.6 R-io-slice-mut-recv-loan ❌ R-Escape, R-Spawn: a `slice_mut` view of `b.b` is lent to an in-flight `recv`; a child spawned while the recv is pending holds a borrow of `b`, which ends with the block (decision 389), and reads `b.b` beside the `recv` that writes it (decision 1822)
// The view is lent to the in-flight recv, and the spawned child reads `b.b` while the recv is pending. The held task runs beside the body until its `with` ends, so the `recv`'s write through `v` is R-Spawn clause 14 (decision 1822). `Cell` is not `copy`, so the task holds `b` by reference: a byte array alone it would hold as a copy (R-Held clause 4, decision 4865).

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
//~ ERROR R-Escape @59
//~ ERROR R-Spawn @60
fn main[rx: Reactor, th: Threads, al: Alloc, p: Panic]() -> Int {
    with ex = Pool[rx, th](slots[al]()) {
        match ex.socket(ex.waker(), b"\x04\x00\x02\x00\x7f\x00\x00\x01", 1) {
            Ok(l) => {
                let b = Cell { b: array_repeat(0u8, 4) };
                let v = slice_mut[p](array_view_mut(&mut b.b), 0, 2);
                ex.spawn(|| -> Unit { let x = byte_at[p](array_view(&b.b), 0); () });
                let r3 = ex.recv(ex.waker(), &l, v) on_abort { ex.close(ex.waker(), l); () };
                ex.close(ex.waker(), l);
                event("data")
            },
            Err(e) => event("socket")
        }
    };
    0
}
struct Cell: forget { b: Array[4] u8 }
