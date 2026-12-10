// corpus.md §5.K.170 R-spawn-pool-gen-new-beside-stale-live ❌ R-Spawn: a task tests a freed `Gen` handle while the executor's body's `gen_new` reuses its slot
// A-spawn-arena-alloc-beside-handle-read's neighbour for a pool: a node allocation writes the pool's allocator state and the slot the node takes, storage every `Gen[p]` handle indexes (R-Owner clause 12), so the body's `gen_new`, after it suspended on the executor, writes what the task's `gen_live` reads. Run unchecked, the node takes the freed slot 0 while the task reads its generation: `violation[data-race]` on pool slot 0.
//~ ERROR R-Spawn @37
//~ UNCHECKED violation data-race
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
fn main[th: Threads, al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, 1);
    gen_free[pn](p, g);
    let v = 0;
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let b = gen_live(p, g); () });
        n.yield_now();
        let g2 = gen_new(p, 2);
        v = gen_get[pn](g2)
    };
    destroy p;
    v
}
