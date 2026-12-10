// corpus.md §5.R.6 R-sharedstate-undeclared-write ❌ R-SharedState: a clause writes a field its handler does not declare `mut`, reported in the handler (Claims probe p5_write)
// `Count(n: Int)` declares no `mut` field, so its `shared` token is portable and a task may capture it (R-SharedState clause 4, read from the declaration). The clause writing `self.n` exceeds that declaration: R-SharedState at the write, in the handler, never at a `with` or a hand-over that relies on it (design Principle 5; decision 647). Before, the write made the token affine and the error was R-Spawn at the hand-over. Unchecked, two tasks tick `n` on two threads (data-race monitor). With `mut n: Int` it is R-Spawn at the hand-over, as R-exec-shared-plain-write.
//~ ERROR R-SharedState @31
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
effect Counter { tail op tick() -> Int; }
handler Count(n: Int) for Counter shared {
    tail tick() { self.n = self.n +% 1; self.n }
}
fn worker[c: Counter]() -> Unit { let x = c.tick(); }
fn main[th: Threads, al: Alloc]() -> Int {
    with c = Count(0) {
        with t = Exec[th](slots[al]()) {
            t.spawn(|| -> Unit { worker[c]() });
            t.spawn(|| -> Unit { worker[c]() })
        };
        0
    }
}
//| use std::task::{Pool, Scope};
//| effect Counter { fn tick() -> Int; }
//| handler Count(n: Int): shared for Counter {
//|     fn tick() { self.n = self.n +% 1; self.n }
//| }
//| fn worker() with Counter { let x = tick(); }
//| fn main() -> Int with Alloc, Reactor, Sys, Threads {
//|     with Count(0) {
//|         with Pool(slots(), 2, atomic(false)) {
//|             with Scope(open()) {
//|                 fork(|| { worker() });
//|                 worker();
//|             }
//|         };
//|         0
//|     }
//| }
