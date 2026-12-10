// corpus.md §5.L.7 R-spawn-gen-pool-destroyed ❌ R-Escape

// A task captures a `Gen[p]` handle and the executor's body destroys the pool `p` before the `with` ends, which bounds the task: R-Escape where the body ends with the task still running (decision 257). Region-liveness monitor.
//~ ERROR R-Escape @38
//~ UNCHECKED violation region-liveness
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
fn main[th: Threads, al: Alloc, pa: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, P { x: 1 });
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let v = gen_get[pa](g).x; if v == 1 { event("c1") } else { event("cx") } });
        destroy p;
        ()
    };
    0
}
