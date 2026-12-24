// corpus.md §5.R.1 R-exec-held-loop-two-sites-mut ❌ R-Spawn, R-Loan: R-exec-held-loop-later-write with two hand-overs in one iteration, the second moving in `r = &mut x`, which a later iteration reads
// Decision 3180 (mutation pass): a loop carries each hand-over site's run, and the copy `move(r)` puts in the second task's frame, into later iterations; the second run depends on that copy, the loop's second carried entry, so a later iteration's `&mut x` and read of `x` run beside a task writing it. Unchecked, `readable` lets `finally`'s workers run the second task while the body reads `x` (data-race monitor).
// The hand-over in the loop's next pass takes `x` `&mut` again, which ends the loan the last pass's task holds (R-Loan clause 28).
//~ ERROR R-Spawn @55
//~ ERROR R-Spawn @56
//~ ERROR R-Spawn @60
//~ ERROR R-Loan @65
//~ UNCHECKED violation data-race
effect Exec {
    tail op waker() -> Waker;
    once op park(w: Waker) -> Unit;
    tail op wake(w: Waker) -> Unit;
    once op readable(src: Int) -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Pool[rx: Reactor, th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail waker() { slot_new(self.s) }
    once park(w: Waker) cont k { slot_park(self.s, w, k) }
    tail wake(w: Waker) { let b = slot_wake(self.s, w); () }
    once readable(src: Int) cont k { let w = slot_new(self.s); slot_submit[rx](self.s, w, k, op_timeout(src)) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else if slot_inflight(self.s) > 0 {
                    let n = slot_reap[rx](self.s);
                    ()
                } else {
                    break
                }
            }
        };
        loop {
            if slot_parked(self.s) {
                let k = slot_take_parked(self.s);
                cancel k
            } else {
                break
            }
        };
        slot_drop(self.s)
    }
}
fn main[rx: Reactor, th: Threads, al: Alloc]() -> Int {
    let x = 0;
    let go = true;
    with ex = Pool[rx, th](slots[al]()) {
        loop {
            if go {
                ex.spawn(|| -> Unit { event("one") });
                let r = &mut x;
                ex.spawn(move(r) || -> Unit { *r = 1; event("two") });
                go = false
            } else {
                ex.readable(1);
                let y = x;
                break
            }
        };
        ()
    };
    x
}
