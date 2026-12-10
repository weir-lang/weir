// corpus.md §5.L.7 R-spawn-parent-writes ❌ R-Spawn

// The executor's body, after it suspended on the executor, writes `x` while a task, which reads it, may be running on the other worker. `x` is a struct that is not `copy`: a held literal captures a `copy` value by value (R-Held clause 4).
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
struct P: forget { v: Int }
fn main[th: Threads, al: Alloc]() -> Int {
    let x = P { v: 0 };
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let y = x.v; () });
        n.yield_now();
        x = P { v: 5 };
    };
    x.v
}
//| use std::task::{Pool, Scope, Tasks};
//| fn go(x: &mut Int) with Tasks {
//|     with Scope(open()) {
//|         fork(|| { let y = *x; });
//|         *x = 5;
//|     }
//| }
//| fn main() -> Int with Alloc, Reactor, Sys, Threads {
//|     let x = 0;
//|     let r = &mut x;
//|     with Pool(slots(), 2, atomic(false)) { spawn(|| go(r)) };
//|     x
//| }
