// corpus.md §5.R.6 R-io-submit-foreign ❌ R-Device, R-Migrate
// The `socket` clause pushes its own continuation `k` into a `Queue` field and submits a continuation it pops instead. `slot_submit`'s continuation operand must be the clause's own `k` (R-Device clause 1).

// --- shared setup ---
effect Net2 {
    tail op waker() -> Waker;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
    once op socket(w: Waker, at: &Slice u8, ty: Int) -> Result<Fd, Int>;
    once op nap(w: Waker, ns: Int) -> Unit;
}
handler Q[rx: Reactor](s: Slots[Unit, once], mut q: Queue[Result<Fd, Int>, once]) for Net2 shared strict cross {
    once socket(w: Waker, at: &Slice u8, ty: Int) cont k { push(self.q, k); slot_submit[rx](self.s, w, pop(self.q), op_listen(at, ty, 0)) }
    tail waker() { slot_new(self.s) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[rx](self.s, w, k, op_close(fd)) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns)) }
    finally {
        slot_drop(self.s);
        drop_empty(self.q)
    }
}
// --- case ---
//~ ERROR R-Device @12
//~ ERROR R-Migrate @26
fn main[rx: Reactor, al: Alloc]() -> Unit {
    with ex = Q[rx](slots[al](), queue()) {
        match ex.socket(ex.waker(), b"\x04\x00\x02\x00\x7f\x00\x00\x01", 1) {
            Ok(l) => { ex.close(ex.waker(), l); () },
            Err(e) => ()
        }
    }
}
