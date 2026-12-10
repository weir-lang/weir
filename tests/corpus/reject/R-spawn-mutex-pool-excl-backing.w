// corpus.md §5.F R-spawn-mutex-pool-excl-backing ❌ R-Spawn: a task locks a `Mutex` whose payload is a pool over the exclusive `Trace`, and allocates a node through it
// The mutex depends on what its payload does, the pool's backing instance (decision 660): the lock synchronises the pool, not `Trace`, whose clauses run on the task's thread. Migration monitor.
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
struct Entry: forget copy { hits: Int }
handler Trace[up: Alloc](tag: Int) for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[th: Threads, al: Alloc, l: Lock]() -> Int {
    with t = Trace[al](0) {
        let m = mutex(pool[t]());
        with x = Exec[th](slots[al]()) {
            x.spawn(|| -> Unit { l.with_lock(&m, |p: &mut Pool| -> Unit { let g = gen_new(*p, Entry { hits: 1 }); () }) });
            ()
        };
        destroy m;
        1
    }
}
