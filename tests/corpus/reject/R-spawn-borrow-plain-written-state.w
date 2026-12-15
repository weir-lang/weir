// corpus.md §5.S.1 R-spawn-borrow-plain-written-state ❌ R-HandOut, R-Spawn, R-SharedState

// Decision 283: a task reads `*r`, a borrow of the state of `Cell`, a `shared` handler whose `set` writes it plainly, while a second task performs `c.set()` (data-race monitor).
//~ ERROR R-HandOut @34
//~ ERROR R-SharedState @34
//~ ERROR R-Spawn @39
//~ ERROR R-Spawn @40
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
effect G { tail op get() -> &Int; tail op set() -> Unit; }
handler Cell(mut v: Int) for G shared { tail get() { &self.v } tail set() { self.v = 9 } }
fn main[th: Threads, al: Alloc]() -> Unit {
    with c = Cell(1) {
        let r = c.get();
        with m = Exec[th](slots[al]()) {
            m.spawn(|| -> Unit { let y = *r; });
            m.spawn(|| -> Unit { c.set() })
        }
    }
}
