// corpus.md §5.F A-task-resumed-on-other-worker ✅ A task started on one `par` worker suspends on `H`, and another worker resumes it; each worker holds an `affine` local of its own across the `resume`, which the task's migration never carries (decision 577)
// The task's base is the frame that `resume k(())` hands back to the worker resuming it; the worker's `Aff` stays on its own strand whichever task it ran. Ported from a deferred `NurseryOn` child started at its block's end (the `Spawn` stack is gone).
//~ OUTCOME value 0
//~ EVERY value 0
effect E { once op wait() -> Unit; tail op go(f: held fn() -> Unit) -> Unit; }
struct Aff: forget affine { v: Int }
handler H[th: Threads](s: Slots[Unit, once]) for E shared strict cross {
    once wait() cont k { slot_push_ready(self.s, k) }
    tail go(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let a = Aff { v: i };
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s);
                    let z = a.v;
                    ()
                } else { break }
            }
        };
        slot_drop(self.s)
    }
}
fn main[th: Threads, al: Alloc]() -> Int {
    with e = H[th](slots[al]()) {
        e.go(|| -> Unit { e.wait(); e.wait(); () });
        e.go(|| -> Unit { e.wait(); () });
        ()
    };
    0
}
