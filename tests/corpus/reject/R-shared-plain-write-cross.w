// corpus.md §5.R.4 R-shared-plain-write-cross ❌ R-Spawn

// As R-spawn-shared-inst, and a second task pings too: two plain read-modify-writes of `self.n` on two threads, the task through `Relay` (data-race monitor).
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
effect E { tail op ping() -> Unit; }
effect L { tail op log() -> Unit; }
handler H(mut n: Int) for E shared { tail ping() { self.n = self.n +% 1 } }
handler Relay[e: E] for L shared { tail log() { e.ping() } }
fn main[th: Threads, al: Alloc]() -> Unit {
    with h = H(0) {
        with l = Relay[h] {
            with t = Exec[th](slots[al]()) {
                t.spawn(|| -> Unit { l.log() });
                t.spawn(|| -> Unit { h.ping() })
            }
        }
    }
}
