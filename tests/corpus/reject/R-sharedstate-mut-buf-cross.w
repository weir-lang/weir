// corpus.md §5.R.4 R-sharedstate-mut-buf-cross ❌ R-Spawn, R-ShapeStable, W-Type, R-SharedState: a `Buf` field declared `mut` and written plainly, not behind a `Mutex`, keeps `H`'s token non-portable
// The push hands `&mut self.q` beside `al`, a Δ_inst capability, which reaches nothing the clause received: no R-Loan there (R-Loan clause 27, decision 9630).
//~ ERROR R-ShapeStable @38
//~ ERROR R-SharedState @38
//~ ERROR W-Type @38
//~ ERROR R-Spawn @48
//~ ERROR R-Spawn @49
// A-sharedstate-mutex-buf-cross's neighbour without the `Mutex`: `ping` pushes on `self.q` plainly, which only a `mut` field admits (R-SharedState clause 2), so the `shared` handler's token stays on one thread (clause 4) and neither task may capture it. Data-race monitor.
//~ UNCHECKED violation data-race
use std::buf::{Buf, Buf::with_capacity as buf_with_capacity, Buf::push as buf_push};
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
effect E { tail op ping() -> Unit; tail op get() -> usize; }
effect L { tail op log() -> Unit; }
handler H<s: region>[al: Alloc[s], f: Free[s]](mut q: Buf<Int>[s]) for E shared {
    tail ping() { buf_push<Int>[al](&mut self.q, 1) }
    tail get() { self.q.len }
    finally { let q = self.q; destroy[f] q }
}
handler Relay[e: E] for L shared { tail log() { e.ping() } }
fn main[th: Threads, al: Alloc, f: Free]() -> usize {
    let v = buf_with_capacity<Int>[al](0usize);
    with h = H[al, f](v) {
        with l = Relay[h] {
            with t = Exec[th](slots[al]()) {
                t.spawn(|| -> Unit { l.log() });
                t.spawn(|| -> Unit { h.ping() })
            }
        };
        h.get()
    }
}
