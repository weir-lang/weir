// corpus.md §5.R.1 R-cross-park-frame-write ❌ R-Escape: R-cross-handout-frame-write with the continuation parked under a fresh waker and woken in the same clause before the write; unchecked, a data race
// Decision 2601 (hole, found by mutation in decision 2600's pass): `slot_park` stores `k` as `slot_push_ready` does, and the `slot_wake` (here, or another worker's clause) readies it for any worker, so the frame is gone at the park. Unchecked, the resumed task's `r.v = 1` on the second worker and the clause's `b.v = 7` race on path 12 (decision 2680); a monitor that ran the task on the clause's strand would see none, and the run would end in value 1 or 7 by the schedule.
//~ ERROR R-Escape @9
//~ UNCHECKED violation data-race
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; once op yield(b: &mut B) -> Unit; }
struct B: forget { v: Int }
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    once yield(b: &mut B) cont k { let w = slot_new(self.s); slot_park(self.s, w, k); let n = slot_wake(self.s, w); b.v = 7 }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) { let k = slot_take(self.s); resume k(()); slot_done(self.s) } else { break }
            }
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    let y = B { v: 0 };
    with ex = Pool[th](slots[al]()) {
        let r = &mut y;
        ex.spawn(|| -> Unit { ex.yield(r); r.v = 1; () });
        ()
    };
    y.v
}
