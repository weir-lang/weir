// corpus.md §5.R.1 A-cross-finally-state-around-resume ✅ A one-worker `cross` executor's `finally` writes its `mut` counter between the `resume`s of its `with` body, whose `tick` clause bumps it: `resume` is a call, so no race (decision 2640)
// The body is a task of `H` (decision 2550) and runs on a strand of its own, but the worker that resumes it runs it as a call: the body's run follows the worker's code before the `resume` and precedes the code after it. Before decision 2640 the data-race monitor ordered neither, so `finally`'s `self.n +% 10` after the first `resume` raced with the first `tick`, and the second `tick` with that write. Value 0 on the one path, the counter at 22.
//~ OUTCOME value 0
//~ EVERY value 0
//~ TRACE 22
effect E { once op wait() -> Unit; tail op tick() -> Unit; }
handler H(s: Slots[Unit, once], mut n: Int) for E cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    tail tick() { self.n = self.n +% 1 }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s);
                self.n = self.n +% 10
            } else {
                break
            }
        };
        slot_drop(self.s);
        if self.n == 22 { event("22") } else { event("other") }
    }
}
fn main[al: Alloc]() -> Int {
    with e = H(slots[al](), 0) {
        e.wait();
        e.tick();
        e.wait();
        e.tick()
    };
    0
}
