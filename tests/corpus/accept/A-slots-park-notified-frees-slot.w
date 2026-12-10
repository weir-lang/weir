// corpus.md §5.K.203 A-slots-park-notified-frees-slot ✅ R-FrameAlloc clause 1: a park on a notified slot frees it, so the next `slot_new` of a table whose slot array is full reuses it and its backing allocates nothing
// (kills `src/interp/slots.rs:214:9: replace M<'a, 'p, 't>::slot_unuse with ()`, `src/interp/slots.rs:377:37: replace == with != in M<'a, 'p, 't>::slot_op`; decision 6251) As A-framealloc-slots-counted, with sixteen slots: the array's two chunks (8 and 8 slots) are full, so a seventeenth slot would take a third chunk through `Log` (an `a`); the park on the woken sixteenth frees it and the last `waker()` reuses it.
//~ OUTCOME value 0
//~ TRACE a, n, a, n, n, n, n, n, n, n, n, a, n, n, n, n, n, n, n, p, n, f, f, f
effect X {
    tail op waker() -> Waker;
    tail op wake(w: Waker) -> Bool;
    once op park(w: Waker) -> Unit;
}
handler T(s: Slots[Unit, once]) for X shared strict cross {
    tail waker() { event("n"); slot_new(self.s) }
    tail wake(w: Waker) { slot_wake(self.s, w) }
    once park(w: Waker) cont k { event("p"); slot_park(self.s, w, k) }
    finally {
        loop {
            if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
        };
        slot_drop(self.s)
    }
}
handler Log[up: Alloc] for Alloc shared region up {
    tail alloc(l: Layout) { event("a"); up.alloc(l) }
    tail free(p: Mem[_]) { event("f"); up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn main[al: Alloc]() -> Int {
    with b = Log[al] {
        with t = T(slots[b]()) {
            let i = 0;
            loop { if i == 15 { break } else { let w = t.waker(); i = i +% 1 } };
            let w = t.waker();
            let woke = t.wake(w);
            t.park(w);
            let v = t.waker();
            ()
        }
    };
    0
}
