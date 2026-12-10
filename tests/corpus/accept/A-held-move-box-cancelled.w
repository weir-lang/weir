// corpus.md §5.R.3 A-held-move-box-cancelled ✅ A cancelling executor cancels an unstarted task that owns a moved `Box<Node>`: the task's start is a cancellable point, where the list's guard destroys it (R-Held clause 9; decision 1040; value 1, trace `node destroyed`)

// `Drain` cancels every task it takes, so the body never runs; the `on_abort` guard of the move list runs at the task's start instead.
//~ OUTCOMES value 1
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
struct Node: destruct { v: Int } drop { event("node destroyed") }
fn main[al: Alloc, fr: Free]() -> Int {
    let n = new[al] Node { v: 7 };
    with ex = Drain(slots[al]()) {
        ex.spawn(move(n on_abort { destroy n }) || -> Unit {
            event("ran");
            destroy n
        })
    };
    1
}
//| spawn(move(n) || { event("ran"); destroy n })
