// corpus.md §5.L.6 R-spawn-shared-inst ❌ R-Spawn

// As R-spawn-excl-inst with `H` shared: `H` writes `self.n` plainly, so its token is affine (R-SharedState), and so is the relay's, whose Δ_inst holds it. Only the task pings, so no run races (static only). Was A-spawn-shared-inst ✅ (decision 133).
//~ ERROR R-Spawn @36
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
            with t = Exec[th](slots[al]()) { t.spawn(|| -> Unit { l.log() }) }
        }
    }
}
//| use std::task::{Pool};
//| effect E { fn ping(); }
//| effect L { fn log(); }
//| handler H(mut n: Int): shared for E with Panic { fn ping() { self.n = self.n + 1 } }
//| handler Relay: shared for L with e: E { fn log() { e.ping() } }
//| fn main() with Panic, Alloc, Reactor, Sys, Threads {
//|     with h = H(0) {
//|         with l = Relay {
//|             with Pool(slots(), 2, atomic(false)) { spawn(|| { l.log() }) }
//|         }
//|     }
//| }
