// corpus.md §5.R.8 R-spawn-child-throw-outside-shared ❌ R-Held: R-spawn-child-throw-outside with the handler declared `shared`
// A portable token was always admitted by the capture test (R-Spawn clause 17); the abort is what R-Held clause 8 rejects (R-Spawn clause 23 before, decision 6170).
//~ ERROR R-Held @31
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
handler Fail for Throw<Int> shared { raise throw(e: Int) { e } }
fn main[th: Threads, al: Alloc]() -> Int {
    with t = Fail {
        with x = Exec[th](slots[al]()) { x.spawn(|| -> Unit { t.throw(3) }) };
        1
    }
}
