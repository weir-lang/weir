// corpus.md §5.F R-spawn-owner-excl-backing ❌ R-Spawn: a task captures an arena whose backing `Trace` is exclusive; the arena's chunk refills enter `Trace` on the task's thread
// The repro of decision 660 (found by `just mutate 30`, mutant 10603 of A-arena-chunk-sizes). `s` depends on `t`'s instance (decision 641), and a use of the owner enters it, so what reaches that instance other than through its state moves with the owner (R-Spawn clause 17). Migration monitor.
//~ ERROR R-Spawn @34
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
        let s = arena[t]();
        with x = Exec[th](slots[al]()) {
            x.spawn(|| -> Unit { with s { let f = alloc_raw<Int>[s.alloc](140000usize); () }; });
            ()
        };
        1
    }
}
