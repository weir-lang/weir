// corpus.md §5.K.19 A-slot-stale-waker-park ✅ A waker of `b`'s table parked in `a`'s table, which has a slot of the same index, is stale

// --- case ---
// Outcome halt "park with a stale waker". (executor mutation pass; kills `key`'s table guard → `true`) `w` names a slot of `b`'s table: parking it in `a`'s table is a stale-waker park and halts, though `a` has a slot with the same index.
//~ OUTCOME halt "park with a stale waker"
//~ EVERY halt "park with a stale waker"
effect X { tail op waker() -> Waker; once op park(w: Waker) -> Unit; }
handler T(s: Slots[Unit, once]) for X {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    finally { slot_drop(self.s) }
}
fn main[al: Alloc]() -> Int {
    with a = T(slots[al]()) {
        with b = T(slots[al]()) {
            let w = b.waker();
            let v = a.waker();
            a.park(w)
        }
    };
    0
}
