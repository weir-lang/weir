// corpus.md §5.R.3 R-held-move-linear-unguarded ❌ R-Edge

// A linear `Tok` moves into a task with no guard: cancelled before it starts, the task leaves it unconsumed (linear monitor).
//~ ERROR R-Edge @26
//~ UNCHECKED violation linear
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Drain(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                cancel k;
                slot_done(self.s)
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
struct Tok: linear { n: Int }
fn main[al: Alloc]() -> Int {
    let t = Tok { n: 1 };
    with ex = Drain(slots[al]()) {
        ex.spawn(move(t) || -> Unit { discard t })
    };
    0
}
//| spawn(move(t) || discard t)
