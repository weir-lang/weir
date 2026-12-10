// corpus.md §5.F R-spawn-child-installs-nursery-callee-spawns ❌ R-Spawn, R-FrameAlloc, R-Migrate: as R-spawn-child-installs-nursery-over-excl with the inner hand-over in a callee given `k`: the call enters `k` and its table's `t`
// Decision 7610: the callee's summary enters its `Tasks` parameter, instantiated at `k` with what `k` reaches, `t` among it (R-Loan clause 2). `sp` may suspend under `k`, whose `finally` the outer task holds (R-Migrate). Migration monitor.
//~ ERROR R-Spawn @36
//~ ERROR R-FrameAlloc @36
//~ ERROR R-Migrate @36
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
fn sp[s: Tasks]() -> Unit { s.spawn(|| -> Unit { () }) }
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Trace[al](0) {
        with x = Exec[th](slots[al]()) {
            x.spawn(|| -> Unit { with k = Exec[th](slots[t]()) { sp[k]() } });
            ()
        };
        1
    }
}
