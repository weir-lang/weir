// corpus.md §5.F R-spawn-child-arena-over-excl ❌ R-Spawn: a task allocates by `alloc_ref` in a captured arena whose backing `Trace` is exclusive, the executor's table allocated from another `Alloc`: the arena's chunk refill enters `Trace` on the task's thread
// Hunt probe h29 of decision 7910 (spikes/r7820-spawn/hunt/). A task's tokens are its identity set (R-Spawn clause 6): the instances its code enters and the owner backings its allocations run (`Eff::backs`); an identity set of `Eff::caps` alone missed this backing. Migration monitor.
//~ ERROR R-Spawn @35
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
struct P: forget copy { x: Int }
handler Trace[up: Alloc](tag: Int) for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Trace[al](0) {
        let a = arena[t]();
        with x = Exec[th](slots[al]()) {
            x.spawn(|| -> Unit { let r = alloc_ref(a, P { x: 1 }); () });
            ()
        };
        1
    }
}
