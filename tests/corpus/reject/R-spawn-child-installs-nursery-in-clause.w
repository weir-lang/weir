// corpus.md §5.F R-spawn-child-installs-nursery-in-clause ❌ R-Spawn, R-Bound: a task installs `Run[th, t]`, whose clause installs an executor whose table allocates over its Δ_inst and hands a task to it: performing on `w` enters `t` on the task's thread
// Decision 7610: `Run`'s clause names `a` only in an installation's table, so the `with` of `Run` records no use of `t`; the perform on `w` enters `w` and its Δ_inst `t` (R-Loan clause 2). `Run`'s table needs a portable `Alloc` (R-FrameAlloc through R-Bound at the `with`). Migration monitor.
//~ ERROR R-Spawn @36
//~ ERROR R-Bound @36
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
effect Go { tail op go() -> Unit; }
handler Run[th: Threads, a: Alloc] for Go { tail go() { with k = Exec[th](slots[a]()) { k.spawn(|| -> Unit { () }); () } } }
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Trace[al](0) {
        with x = Exec[th](slots[al]()) {
            x.spawn(|| -> Unit { with w = Run[th, t] { w.go() } });
            ()
        };
        1
    }
}
