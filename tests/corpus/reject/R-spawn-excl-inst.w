// corpus.md §5.L.6 R-spawn-excl-inst ❌ R-Spawn

// A shared handler whose clauses perform on an exclusive `h` (its Δ_inst) carries `h` wherever its token goes: it is not portable, and no task may capture it.
//~ ERROR R-Spawn @37
//~ UNCHECKED violation migration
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
handler H(mut n: Int) for E { tail ping() { self.n = self.n +% 1 } }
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
//| handler H(mut n: Int) for E with Panic { fn ping() { self.n = self.n + 1 } }
//| handler Relay: shared for L with E { fn log() { ping() } }
//| fn main() with Panic, Alloc, Reactor, Sys, Threads {
//|     with H(0) {
//|         with Relay {
//|             with Pool(slots(), 2, atomic(false)) { spawn(|| { log() }) }
//|         }
//|     }
//| }
