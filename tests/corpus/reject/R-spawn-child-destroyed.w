// corpus.md §5.L.7 R-spawn-child-destroyed ❌ R-Escape

// A task runs no later than its executor's `with` ends: `g`, which it reads, is destroyed in the body before then: R-Escape where the body ends with the task still running.
//~ ERROR R-Escape @36
//~ UNCHECKED violation object-liveness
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
struct G: destruct { v: Int } drop { event("drop") }
fn main[th: Threads, al: Alloc]() -> Int {
    let g = G { v: 1 };
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { let v = g.v; event("child") });
        destroy g;
    };
    0
}
//| use std::task::{Pool, Scope};
//| struct G: destruct { v: Int } drop { event("drop") }
//| fn main() -> Int with Alloc, Reactor, Sys, Threads {
//|     let g = G { v: 1 };
//|     with Pool(slots(), 2, atomic(false)) {
//|         with Scope(open()) {
//|             fork(|| { let v = g.v; event("child") });
//|             destroy g;
//|         }
//|     };
//|     0
//| }
