// corpus.md §5.R.1 R-exec-holds-own-cap-rc ❌ R-Bound: `twice` holds an `Rc` across `ex.pause` besides `ex`: that failure infers `ex: any`, which the `strict` `Loop` does not meet
//~ ERROR R-Bound @27
effect Exec { once op pause() -> Unit; }
handler Loop(s: Slots[Unit, once]) for Exec shared strict cross {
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
fn twice[ex: Exec, al: Alloc, fr: Free]() -> Unit {
    let r = rc[al](1);
    ex.pause() on_abort { destroy r };
    let y = *r;
    destroy r;
    ex.pause()
}
fn main[al: Alloc, fr: Free]() -> Int {
    with ex = Loop(slots[al]()) { twice[ex, al, fr]() };
    0
}
