// corpus.md §5.D.1 R-cancelled-answer-device ❌ W-Type (R-Clause clause 13, R-Device clause 7): a body whose device op was cancelled ends with no value where its wrapper is resumed
// No clause writes `cancel`: the device ends the op by `-ECANCELED`, and the `resume` that takes the completion cancels the body.
//~ ERROR W-Type @21
//~ UNCHECKED ill-formed
effect T { tail op waker() -> Waker; once op sleep(w: Waker, ns: Int) -> Unit; }
handler H[rx: Reactor](s: Slots[Unit, once]) for T shared strict cross {
    tail waker() { slot_new(self.s) }
    once sleep(w: Waker, ns: Int) cont k { slot_submit[rx](self.s, w, k, op_timeout(ns)); slot_cancel[rx](self.s, w); 5 }
    finally {
        let n = slot_reap[rx](self.s);
        if slot_next(self.s) {
            let k = slot_take(self.s);
            let z: Int = resume k(());
            if z == 7 { event("seven") } else { event("other") };
            slot_done(self.s)
        } else { () };
        slot_drop(self.s)
    }
}
fn main[rx: Reactor, al: Alloc]() -> Int {
    with ex = H[rx](slots[al]()) { ex.sleep(ex.waker(), 3000000000); 7 }
}
