// corpus.md §5.K.14 R-spawn-parent-writes-through ❌ R-Spawn

// The executor's body, after it suspended on the executor, writes through `r`, which points at `x.v`, while a task that reads `x.v` may be running. (kills `src/check/expr.rs:928:57: delete ! in Checker<'p>::write_access`)
//~ ERROR R-Spawn @37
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
    let r = &mut x.v;
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let y = x.v; () });
        n.yield_now();
        *r = 5;
    };
    x.v
}
//| use std::task::{Pool, Scope};
//| struct P { v: Int }
//| fn main() -> Int with Alloc, Reactor, Sys, Threads {
//|     let s = P { v: 0 };
//|     let r = &mut s;
//|     with Pool(slots(), 2, atomic(false)) {
//|         spawn(|| {
//|             with Scope(open()) {
//|                 fork(|| { let y = s.v; () });
//|                 r.v = 5;
//|             }
//|         })
//|     };
//|     s.v
//| }
