// corpus.md §5.R.1 A-shield-cancelled-halts-its-own ✅ `shield` clause 3: cancelling the task suspended inside `shield` halts, whichever task suspended after it
// The task that waits outside the shield suspends last, so what the executor saw last says nothing of the one it cancels.
//~ OUTCOME halt "cancel of a suspension inside `shield`"
//~ TRACE last
effect T { once op y() -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler X(s: Slots[Unit, once]) for T shared strict cross {
    once y() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        let n = 0;
        loop {
            if slot_next(self.s) {
                let k = slot_take(self.s);
                n = n +% 1;
                if n == 3 { cancel k } else { resume k(()) };
                slot_done(self.s)
            } else { break }
        };
        slot_drop(self.s)
    }
}
fn main[al: Alloc]() -> Unit {
    with t = X(slots[al]()) {
        t.spawn(|| -> Unit { shield { t.y() }; event("on") });
        t.spawn(|| -> Unit { event("last"); t.y(); event("ran") });
        ()
    }
}
