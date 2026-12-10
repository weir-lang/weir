// corpus.md §5.R.6 R-io-fail-at-in-clause ❌ R-Par: `slot_fail_at` and `slot_short_at` are the scheduler loop's, written only in `finally`: a clause runs inside one of the tasks whose op it would complete

//~ ERROR R-Par @14
//~ ERROR R-Par @15
effect Dev {
    tail op waker() -> Waker;
    once op nap(w: Waker, ns: Int) -> Unit;
    tail op pump() -> Int;
}
handler Timers[lb: Loopback](s: Slots[Unit, once]) for Dev shared strict cross {
    tail waker() { slot_new(self.s) }
    once nap(w: Waker, ns: Int) cont k { slot_submit[lb](self.s, w, k, op_timeout(ns)) }
    tail pump() {
        let f = slot_fail_at[lb](self.s, 0, 104);
        slot_short_at[lb](self.s, 0, 7) +% f
    }
    finally {
        loop {
            if slot_inflight(self.s) > 0 {
                let r = slot_reap[lb](self.s);
                ()
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn main[lb: Loopback, al: Alloc]() -> Int {
    with ex = Timers[lb](slots[al]()) {
        ()
    };
    1
}
