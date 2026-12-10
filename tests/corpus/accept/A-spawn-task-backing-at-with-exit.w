// corpus.md §5.K.155 A-spawn-task-backing-at-with-exit ✅ R-Held: as R-spawn-mutex-pool-excl-backing with `Trace` `shared`: the task allocates through the pool, whose backing runs for the code at the executor's `with`, where `finally` drives the task (value 1)
// Decision 13700 (control conformance, found by mutation: `WEIR_MUT_SEED=1`, mutant 65469 of R-spawn-mutex-pool-excl-backing). The check entered the task's backings only where it was handed over; the run attributes `Trace`'s clause to the `with` of `Exec`, whose exit runs the task (R-Held clause 8), so `explore --conform` named a backing entry the graph lacked there.
//~ OUTCOME value 1
//~ EVERY value 1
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
handler Trace[up: Alloc](tag: Int) for Alloc shared region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
}
fn main[th: Threads, al: Alloc, l: Lock]() -> Int {
    with t = Trace[al](0) {
        let m = mutex(pool[t]());
        with x = Exec[th](slots[al]()) {
            x.spawn(|| -> Unit {
                l.with_lock(&m, |p: &mut Pool| -> Unit {
                    let g = gen_new(*p, Entry { hits: 1 });
                    ()
                })
            });
            ()
        };
        destroy m;
        1
    }
}
