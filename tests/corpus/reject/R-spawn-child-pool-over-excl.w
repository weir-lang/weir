// corpus.md §5.F R-spawn-child-pool-over-excl ❌ R-Spawn: as R-spawn-child-arena-over-excl with a generational pool and `gen_new`: the pool's allocation enters its exclusive backing on the task's thread
// Hunt probe h43 of decision 7910. The task's identity set (R-Spawn clause 6) holds the backing its `gen_new` runs (`Eff::backs`). Migration monitor.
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
        let p = pool[t]();
        with x = Exec[th](slots[al]()) {
            x.spawn(|| -> Unit { let g = gen_new(p, P { x: 1 }); () });
            ()
        };
        destroy p;
        1
    }
}
