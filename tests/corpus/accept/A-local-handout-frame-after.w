// corpus.md §5.R.1 A-local-handout-frame-after ✅ R-cross-handout-frame-write's neighbour under a non-`cross` handler: the clause writes through its `&mut` parameter after `slot_push_ready` and `slot_park`, and the frame is still its own, since one worker takes nothing from the table before the clause returns
// Decision 2601: a non-`cross` handler runs neither `par` (R-Par) nor tasks (R-Held), so a continuation it stores waits until the worker running the clause returns to its `finally`; only a `cross` handler's hand-out ends the frame (value 22 on every path).
//~ OUTCOME value 22
//~ EVERY value 22
effect E { once op wait(b: &mut Int) -> Unit; once op nap(b: &mut Int) -> Unit; }
handler Local(s: Slots[Unit, once]) for E {
    once wait(b: &mut Int) cont k { slot_push_ready(self.s, k); *b = *b +% 1 }
    once nap(b: &mut Int) cont k { let w = slot_new(self.s); slot_park(self.s, w, k); let n = slot_wake(self.s, w); *b = *b +% 10 }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                resume k(());
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    with e = Local(slots[al]()) {
        e.wait(&mut n);
        e.nap(&mut n);
        n = n +% 11
    };
    n
}
