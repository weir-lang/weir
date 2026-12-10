// corpus.md §5.S.1 R-spawn-state-mut-entered ❌ R-Spawn

// `H(r)` holds `r = &mut b.v`; `h.bump()`, performed while a task that reads `b.v` may run (the executor's body suspended on the executor and installed `H` after), writes `b.v` through it (decision 150). Unchecked: violation data-race.
//~ ERROR R-Spawn @39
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
struct S: forget { v: Int }
effect B { tail op bump() -> Unit; }
handler H(mut p: &mut Int) for B { tail bump() { *self.p = 1; } }
fn main[th: Threads, al: Alloc]() -> Int {
    let b = S { v: 0 };
    let r = &mut b.v;
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let y = b.v; () });
        n.yield_now();
        with h = H(r) { h.bump() }
    };
    b.v
}
