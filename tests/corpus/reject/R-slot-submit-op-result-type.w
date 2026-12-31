// corpus.md §5.K.33 R-slot-submit-op-result-type ❌ W-Type: `slot_submit` of `op_listen`, whose completion is `Result<Fd, Int>`, in the clause of an op returning `Result<Int, Int>`
// (kills `src/check/handlers.rs:2133:13: delete field op_ret from struct ClauseCtx expression in Checker<'p>::check_clause`) The device op's completion resumes the clause's `k`, so it must be the op's result type (R-Device); run unchecked, the `Fd` reaches `v`, which drops it unconsumed (linear monitor).
//~ ERROR W-Type @11
//~ UNCHECKED violation linear
effect Net {
    tail op waker() -> Waker;
    once op listen(w: Waker, at: &Slice u8, backlog: Int) -> Result<Int, Int>;
}
handler Pool[rx: Reactor](s: Slots[Unit, once]) for Net shared strict cross {
    tail waker() { slot_new(self.s) }
    once listen(w: Waker, at: &Slice u8, backlog: Int) cont k { slot_submit[rx](self.s, w, k, op_listen(at, backlog, 0)) }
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
fn main[rx: Reactor, al: Alloc]() -> Unit {
    with ex = Pool[rx](slots[al]()) {
        match ex.listen(ex.waker(), b"\x04\x00\x90\x1f\x7f\x00\x00\x01", 4) { Ok(v) => (), Err(e) => () }
    }
}
