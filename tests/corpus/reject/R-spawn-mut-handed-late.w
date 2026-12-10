// corpus.md §5.S.1 R-spawn-mut-handed-late ❌ R-Spawn

// `p = &mut b.v`, taken before the task that reads `b.v` is handed over, is handed to `store` while the task may run, the executor's body having suspended on the executor: the callee writes through it at the call (R-Spawn, decision 148). Unchecked: violation data-race.
//~ ERROR R-Spawn @38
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
struct B: forget { v: Int }
fn store(dst: &mut Int, v: Int) -> Unit { *dst = v; }
fn main[th: Threads, al: Alloc]() -> Int {
    let b = B { v: 0 };
    let p = &mut b.v;
    with m = Exec[th](slots[al]()) {
        m.spawn(|| -> Unit { let y = b.v; () });
        m.yield_now();
        store(p, 1)
    };
    b.v
}
