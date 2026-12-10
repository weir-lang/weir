// corpus.md §5.L.7 R-spawn-mut-capture ❌ R-Spawn

// A task holding `&mut` to shared storage may write through it: it races with its sibling. Data-race monitor (decision 134). Each hand-over is R-Spawn; the second is no longer R-Loan as well, as the second `NurseryOn` child was.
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
fn bump(p: &mut Int) -> Unit { *p = *p +% 1; () }
fn main[th: Threads, al: Alloc]() -> Int {
    let x = 0;
    let m = &mut x;
    with t = Exec[th](slots[al]()) {
        t.spawn(|| -> Unit { bump(m) });
        t.spawn(|| -> Unit { bump(m) })
    };
    x
}
//| use std::task::{Pool, Scope};
//| fn bump(p: &mut Int) with Panic { *p = *p + 1; }
//| fn main() -> Int with Panic, Alloc, Reactor, Sys, Threads {
//|     let x = 0;
//|     let m = &mut x;
//|     with Pool(slots(), 2, atomic(false)) {
//|         with Scope(open()) {
//|             fork(|| bump(m));
//|             fork(|| bump(m))
//|         }
//|     };
//|     x
//| }
