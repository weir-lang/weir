// corpus.md §5.R.1 A-shield-other-task-cancelled ✅ `shield` clause 3: an executor may cancel one task while another is suspended inside `shield`; the shield is that continuation's alone
// `main`'s body suspends inside `shield` last, then `finally` cancels the task, which waits outside any.
//~ OUTCOME value 3
//~ TRACE cut, on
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
fn main[al: Alloc]() -> Int {
    with t = X(slots[al]()) {
        t.spawn(|| -> Unit { t.y() on_abort { event("cut") }; event("ran") });
        t.y();
        shield { t.y() };
        event("on")
    };
    3
}
