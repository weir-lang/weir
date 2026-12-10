// corpus.md §5.R.1 R-exec-holds-own-cap-excl-strict ❌ R-Migrate: A-exec-holds-own-cap-twice's `outer` under an exclusive `strict cross` `Loop`, which migrates the task and whose token may not move: the call is R-Migrate (R-Bound for `ex: any` before decision 1500)
//~ ERROR R-Migrate @22
effect Exec { once op pause() -> Unit; }
handler Loop(s: Slots[Unit, once]) for Exec strict cross {
    once pause() cont k { slot_push_ready(self.s, k) }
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
fn twice[ex: Exec]() -> Unit { ex.pause(); ex.pause(); event("twice") }
fn outer[ex: Exec]() -> Unit { twice[ex](); event("outer") }
fn main[al: Alloc]() -> Int {
    with ex = Loop(slots[al]()) { outer[ex]() };
    0
}
