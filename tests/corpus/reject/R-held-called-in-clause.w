// corpus.md §5.K.18 R-held-called-in-clause ❌ R-Held, R-Envelope

// The clause calls its `held` parameter `f()` instead of passing it to `task(f)`. Static only. (executor mutation pass; kills `held_misuses`'s call guard → `false`)
//~ ERROR R-Held @8
//~ ERROR R-Envelope @8
effect Ex { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler P(s: Slots[Unit, once]) for Ex shared strict cross {
    tail spawn(f: fn() -> Unit) { f() }
    finally {
        loop { if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break } };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    with ex = P(slots[al]()) { ex.spawn(|| -> Unit { event("t") }); () };
    0
}
