// corpus.md §5.S.1 R-spawn-closure-writes-late ❌ R-Spawn

// `let w = || -> Unit { b.v = 1 }` before the task that reads `b.v`, `w()` while it may run, after the executor's body suspended on the executor: a closure's writes count where it runs (decision 148). Unchecked: violation data-race.
//~ ERROR R-Spawn @34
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
fn main[th: Threads, al: Alloc]() -> Int {
    let b = B { v: 0 };
    let w = || -> Unit { b.v = 1 };
    with m = Exec[th](slots[al]()) {
        m.spawn(|| -> Unit { let y = b.v; () });
        m.yield_now();
        w()
    };
    b.v
}
