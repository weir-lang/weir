// corpus.md §5.R.3 R-held-move-then-use ❌ W-Move

// The box `n` moves into the task at the perform; reading it afterwards reads a moved value (object-liveness monitor).
//~ ERROR W-Move @28
//~ UNCHECKED violation object-liveness
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Drain(s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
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
struct Node: destruct { v: Int } drop { event("node destroyed") }
fn main[al: Alloc, fr: Free]() -> Int {
    let n = new[al] Node { v: 7 };
    with ex = Drain(slots[al]()) {
        ex.spawn(move(n on_abort { destroy n }) || -> Unit { destroy n })
    };
    let v = (*n).v;
    v
}
//| spawn(move(n) || destroy n); let v = (*n).v;
