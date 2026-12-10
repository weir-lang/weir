// corpus.md §5.K.12 R-spawn-callback-capture ❌ R-Bound, R-Escape, R-Migrate (R-Spawn in the body before decision 120)

// As R-spawn-callback-arg with `t.spawn(|| -> Unit { g() })`: a task capturing a callback is no more portable than the callback, whose captures (`c: Rc[Int]`) are unknown in `run_child`, so `t`'s bound becomes `local` (R-Bound at the call supplying `Exec`). The task also captures `g`, which ends when `run_child` returns (R-Escape), and `main` holds `c` across a call that may move it (R-Migrate). Migration monitor.
//~ ERROR R-Escape @32
//~ ERROR R-Bound @33
//~ ERROR R-Migrate @33
//~ UNCHECKED violation migration
// --- shared setup ---
effect Tasks {
    once op yield_now() -> Unit;
    tail op spawn(f: held fn() -> Unit) -> Unit;
}
handler Exec[th: Threads](s: Slots[Unit, once]) for Tasks shared strict cross {
    once yield_now() cont k { slot_push_ready(self.s, k) }
    tail spawn(f: fn() -> Unit) { slot_push_ready(self.s, task(f)) }
    finally {
        par[th] i in 0..2 {
            loop {
                if slot_next(self.s) {
                    let k = slot_take(self.s);
                    resume k(());
                    slot_done(self.s)
                } else {
                    break
                }
            }
        };
        slot_drop(self.s)
    }
}
// --- case ---
fn run_child[t: Tasks](g: fn() -> Unit) -> Unit { t.spawn(|| -> Unit { g() }) }
fn main[th: Threads, alloc: Alloc, fr: Free]() -> Int { let c = rc[alloc](1); with t = Exec[th](slots[alloc]()) { run_child[t](|| -> Unit { let x = *c; () }) }; let v = *c; destroy c; v }
