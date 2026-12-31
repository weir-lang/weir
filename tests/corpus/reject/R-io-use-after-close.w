// corpus.md §5.R.6 R-io-use-after-close ❌ R-Linear, R-Escape, W-Move: an `Fd` is used by `accept` after `close` consumed it; the unchecked run's object-liveness monitor catches the moved read first

// --- shared setup ---
effect Net {
    tail op waker() -> Waker;
    once op socket(w: Waker, at: &Slice u8, ty: Int) -> Result<Fd, Int>;
    once op accept(w: Waker, l: &Fd) -> Result<Fd, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once socket(w: Waker, at: &Slice u8, ty: Int) cont k { slot_submit[rx](self.s, w, k, op_listen(at, ty, 0)) }
    once accept(w: Waker, l: &Fd) cont k { slot_submit[rx](self.s, w, k, op_accept(l, 9223372036854775807)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[rx](self.s, w, k, op_close(fd)) }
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
        slot_drop(self.s)
    }
}
// --- case ---
//~ ERROR R-Escape @46
//~ ERROR R-Linear @46
//~ ERROR W-Move @46
//~ UNCHECKED violation object-liveness
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Unit {
    with ex = Pool[rx, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            match ex.socket(ex.waker(), b"\x04\x00\x02\x00\x7f\x00\x00\x01", 1) {
                Ok(l) => {
                    ex.close(ex.waker(), l);
                    let r = ex.accept(ex.waker(), &l);
                    event("used")
                },
                Err(e) => event("socket")
            }
        });
        ()
    }
}
