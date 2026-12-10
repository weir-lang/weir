// corpus.md §5.L.7 R-spawn-guard-later-abort-write ❌ R-Spawn

// A task handed over in an argument, the abort coming from a later one: the guard runs while the task may run (decision 306), the executor's body having suspended on the executor so that the other worker runs the task beside it. The guard writes `i.v`, which the task reads.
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
struct I: forget { v: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn both(a: Unit, b: Unit) -> Unit { () }
fn main[th: Threads, al: Alloc]() -> Int {
    let i = I { v: 0 };
    with n = Exec[th](slots[al]()) {
        n.yield_now();
        with c = Catch { both(n.spawn(|| -> Unit { let y = i.v; () }), c.throw("x")) on_abort { i.v = 1; } }
    };
    i.v
}
