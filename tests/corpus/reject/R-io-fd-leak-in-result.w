// corpus.md §5.R.6 R-io-fd-leak-in-result ❌ R-Linear: an `Fd` a `socket` completion returns is never consumed; the unchecked run reports it as a linear violation at the task's end

// --- shared setup ---
effect Net {
    tail op waker() -> Waker;
    once op socket(w: Waker, at: &Slice u8, ty: Int) -> Result<Fd, Int>;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once socket(w: Waker, at: &Slice u8, ty: Int) cont k { slot_submit[rx](self.s, w, k, op_listen(at, ty, 0)) }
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
//~ ERROR R-Linear @37
//~ UNCHECKED violation linear
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Unit {
    with ex = Pool[rx, th](slots[al]()) {
        ex.spawn(|| -> Unit {
            let r = ex.socket(ex.waker(), b"\x04\x00\x02\x00\x7f\x00\x00\x01", 1);
            event("opened")
        });
        ()
    }
}
