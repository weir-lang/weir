// corpus.md §5.K.203 A-slots-completion-take-frees-slot ✅ R-FrameAlloc clause 1: the `slot_take` of a continuation a device completion readied frees its slot, so the next `slot_new` of a table whose slot array is full reuses it and its backing allocates nothing
// (kills `src/interp/slots.rs:222:9: replace M<'a, 'p, 't>::slot_completed with ()`; decision 6251) Sixteen slots fill the array's two chunks through `Log`; the sixteenth's `op_timeout(0)` completes at `slot_reap` (`r`), and its `slot_take` frees the slot, which the last `waker()` reuses instead of taking a third chunk.
//~ OUTCOME value 0
//~ TRACE a, n, a, n, n, n, n, n, n, n, n, a, n, n, n, n, n, n, n, s, r, n, f, f, f
effect Net {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
}
handler T[rx: Reactor](s: Slots[Unit, once]) for Net shared strict cross {
    tail waker() { event("n"); slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { event("s"); slot_submit[rx](self.s, w, k, op_timeout(ns)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else if slot_reap[rx](self.s) == 1 {
                event("r")
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
handler Log[up: Alloc] for Alloc shared region up {
    tail alloc(l: Layout) { event("a"); up.alloc(l) }
    tail free(p: Mem[_]) { event("f"); up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn main[rx: Reactor, al: Alloc]() -> Int {
    with b = Log[al] {
        with t = T[rx](slots[b]()) {
            let i = 0;
            loop { if i == 15 { break } else { let w = t.waker(); i = i +% 1 } };
            t.nap(t.waker(), 0);
            let v = t.waker();
            ()
        }
    };
    0
}
