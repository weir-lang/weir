// corpus.md §5.F R-spawn-child-installs-nursery-over-excl ❌ R-Spawn, R-FrameAlloc: a task installs an executor whose table allocates over the exclusive `Trace` and hands a task to it: the inner task's frame is a chunk of `t`, taken on the outer task's thread
// The repro of decision 7610 (finding 7388, mutant 179990 of R-spawn-mutex-pool-excl-backing, `WEIR_MUT_SEED=258471896`). The task names `t` only in the installation's table, so it uses no op of `t`; but its perform on `k` enters `k` and, through its table, `t` (R-Loan clause 2), and what a task may enter goes to its thread (R-Spawn clause 6). A table over a non-portable `Alloc` is also R-FrameAlloc, where `NurseryOn[t]` was not. Migration monitor.
//~ ERROR R-Spawn @34
//~ ERROR R-FrameAlloc @35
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
handler Trace[up: Alloc](tag: Int) for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Trace[al](0) {
        with x = Exec[th](slots[al]()) {
            x.spawn(|| -> Unit {
                with k = Exec[th](slots[t]()) {
                    k.spawn(|| -> Unit { () });
                    ()
                };
                ()
            });
            ()
        };
        1
    }
}
