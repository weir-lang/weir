// corpus.md §5.R.6 A-io-drop-inflight-halts ✅ A `finally` that skips draining ends with `slot_drop` on a table whose `listen` is still in flight; the run halts
// --- shared setup ---
effect Net {
    tail op waker() -> Waker;
    once op listen(w: Waker, port: u16, backlog: Int) -> Result<Fd, Int>;
    linear op close(w: Waker, fd: Fd) -> Result<Unit, Int>;
}
handler Leaky[rx: Reactor](s: Slots[Unit, once]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once listen(w: Waker, port: u16, backlog: Int) cont k { slot_submit[rx](self.s, w, k, op_listen(0x7f000001u32, port, backlog)) }
    linear close(w: Waker, fd: Fd) cont k { slot_submit[rx](self.s, w, k, op_close(fd)) }
    finally {
        slot_drop(self.s)
    }
}
// --- case ---
// The body submits `listen` and never gets a completion: the finally drops the table with the entry in flight.
//~ OUTCOME halt "`slot_drop` of a table holding continuations"
fn main[rx: Reactor, al: Alloc]() -> Unit {
    with ex = Leaky[rx](slots[al]()) {
        match ex.listen(ex.waker(), 8080, 4) {
            Ok(l) => { ex.close(ex.waker(), l); () },
            Err(e) => ()
        }
    }
}
