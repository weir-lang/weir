// corpus.md §5.X.1 R-framealloc-slots-unbacked ❌ W-Arity, W-Cap
//
// `slots()` names no allocator for its tasks' frames, and `slots[th]()` names a capability that is not one (R-FrameAlloc clause 1). Static only.
//~ ERROR W-Arity @19
//~ ERROR W-Cap @20
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
            }
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads]() -> Int {
    with ex = Pool[th](slots()) { ex.spawn(|| -> Unit { event("a") }) };
    with ex = Pool[th](slots[th]()) { ex.spawn(|| -> Unit { event("b") }) };
    0
}
