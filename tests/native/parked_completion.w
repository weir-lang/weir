// Decision 6760: a completed op's continuation that its executor does not resume at once keeps
// its completion (R-Device clause 7). The executor takes the `cwd` completion's continuation,
// then by `mode()` (the test replaces it): 0 parks it again, wakes it, takes it again and resumes
// it, so `main` closes the descriptor `cwd` made and answers 1; 1 does the same and cancels it at
// the second take; 2 cancels it at the first. A cancel halts `cancel of a completed op's
// continuation`. Natively 0 read `Ok(Fd 0)`, whose close halted, and 1 and 2 unwound the body.
effect Dev {
    once op cwd() -> Result<Fd, Int>;
    linear op close(fd: Fd) -> Result<Unit, Int>;
}
handler Open[rx: Reactor](s: Slots[Unit, once], mode: Int) for Dev shared strict cross {
    once cwd() cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_cwd()); () }
    linear close(fd: Fd) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_close(fd)); () }
    finally {
        let parked = false;
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                if self.mode == 2 {
                    cancel k
                } else if parked {
                    if self.mode == 1 { cancel k } else { resume k(()) }
                } else {
                    parked = true;
                    let w = slot_new(self.s);
                    slot_park(self.s, w, k);
                    let b = slot_wake(self.s, w);
                    ()
                };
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
fn mode() -> Int { 0 }
fn main[rx: Reactor, al: Alloc]() -> Int {
    let r = 0;
    with ex = Open[rx](slots[al](), mode()) {
        r = match ex.cwd() {
            Ok(d) => match ex.close(d) { Ok(u) => 1, Err(e) => 100 +% e },
            Err(e) => 0 -% e
        }
    };
    r
}
