// corpus.md §5.K.14 R-spawn-parent-writes-field ❌ R-Spawn

// The executor's body, after it suspended on the executor, writes a field of `s` while a task that reads `s` may be running. (kills `src/check/expr.rs:928:54: replace && with || in Checker<'p>::write_access`)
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
    let s = P { v: 0 };
    with n = Exec[th](slots[al]()) {
        n.spawn(|| -> Unit { let y = s.v; () });
        n.yield_now();
        s.v = 5;
    };
    s.v
}
//| use std::task::{Pool, Scope, Tasks};
//| struct P: copy { v: Int }
//| fn go(s: &mut P) with Tasks {
//|     with Scope(open()) {
//|         fork(|| { let y = s.v; () });
//|         s.v = 5;
//|     }
//| }
//| fn main() -> Int with Alloc, Reactor, Sys, Threads {
//|     let s = P { v: 0 };
//|     let r = &mut s;
//|     with Pool(slots(), 2, atomic(false)) { spawn(|| go(r)) };
//|     s.v
//| }
