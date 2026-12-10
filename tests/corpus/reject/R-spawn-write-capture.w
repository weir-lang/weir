// corpus.md §5.L.7 R-spawn-write-capture ❌ R-Spawn

// Tasks share their by-reference captures with the code that handed them over and with each other: writing `x.v` races (contention, as in OxCaml). Data-race monitor: the second task reads `x.v` unordered after the first wrote it (decision 134). `x` is a struct: a held literal captures an `Int` by value (R-Held clause 4).
//~ ERROR R-Spawn @35
//~ ERROR R-Spawn @36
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
struct X: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let x = X { v: 0 };
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { x.v = x.v +% 1; () });
        n.spawn(|| -> Unit { x.v = x.v +% 2; () })
    };
    x.v
}
//| use std::task::{Pool, Scope};
//| fn main() -> Int with Panic, Alloc, Reactor, Sys, Threads {
//|     let x = 0;
//|     with Pool(slots(), 2, atomic(false)) {
//|         with Scope(open()) {
//|             fork(|| { x = x + 1; () });
//|             fork(|| { x = x + 2; () })
//|         }
//|     };
//|     x
//| }
