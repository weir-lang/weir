// corpus.md §5.R.1 R-cross-handout-frame-write ❌ R-Escape: a `once` clause of a two-worker `cross` executor hands its continuation to the table with `slot_push_ready` and then writes through its `&mut` parameter, whose referent another worker may already be running the task beside; unchecked, a data race
// Decision 2601 (hole, found by mutation in decision 2600's pass). In a clause of a `cross` handler the perform site's frame was the clause's until it returned, but a `par` worker may take `k` from the table at once: `b.v = 7` writes `y` beside the resumed task's read `r.v`. Unchecked, the monitor reports that race on path 12: the second worker, which knows nothing of the clause after the hand-out, runs the task on a new strand of it (decision 2680). Before, the task ran on the strand the clause goes on running on, which hid the race (decision 2600), and decision 2640 rightly ordered the race reported at a4cc822d, `main`'s read of `y.v` after the `with`, after the clause's worker. The frame is now gone once `slot_push_ready` or `slot_park` stores a continuation (R-HandOut clause 1), as after `slot_submit`. A-cross-handout-frame-before writes first.
//~ ERROR R-Escape @9
//~ UNCHECKED violation data-race
effect Exec { tail op spawn(f: held fn() -> Unit) -> Unit; once op yield(b: &mut B) -> Unit; }
struct B: forget { v: Int }
handler Pool[th: Threads](s: Slots[Unit, once]) for Exec shared strict cross {
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    once yield(b: &mut B) cont k { slot_push_ready(self.s, k); b.v = 7 }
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
        ex.spawn(|| -> Unit { ex.yield(r); let w = r.v; () });
        ()
    };
    y.v
}
