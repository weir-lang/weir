// corpus.md §5.X.1 A-framealloc-slots-counted ✅ R-FrameAlloc: a `Slots` table's state and slot array come through its backing: an `alloc` at `slots[c]()` and where the slot array grows, a `free` of each at `slot_drop`
//
// `slots[b]()` backs the table with `Log`, a counting `shared` handler over the root (R-FrameAlloc clause 1). The table's state is one `alloc` there (`a` before the first `n`); its slot array grows by a chunk through `Log` at the first slot (8 slots) and at the ninth (8 more), so the nine `waker()`s show `a` twice. A wake of the ninth slot notifies it and the park on it frees it (its continuation is ready at once), so the next `waker()` reuses it and allocates nothing. `slot_drop` gives back the two chunks, then the state: three `f`s. Natively the same clauses run in the same places (`tests/native.rs`).
//~ OUTCOME value 0
//~ TRACE a, n, a, n, n, n, n, n, n, n, n, a, p, n, f, f, f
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
            loop { if i == 8 { break } else { let w = t.waker(); i = i +% 1 } };
            let w = t.waker();
            let woke = t.wake(w);
            t.park(w);
            let v = t.waker();
            ()
        }
    };
    0
}
